module

public import PaperLib.Computability.Weihrauch.Multifunction
public import PaperLib.Computability.Weihrauch.Representation

/-!
# Bundled Computational Problems and Standard Problem Constructors

This module packages partial multi-functions between represented spaces as bundled computational
problems `Weihrauch.Problem X Y`, defines the discrete and Baire-space sequential limit
multi-functions (`Weihrauch.limNatMulti`, `Weihrauch.limMulti`), and develops the standard problem
constructors and operators (`ofFun`, `ofPartialFun`, `ofPFun`, `id`, `idBaire`, `idBool`,
`zeroHeadTest`, `lpo`, `limNat`, `lim`, `prod`, `coprod`, `jump`, `iterJump`, `finParallel`, and
`infParallel`) together with their definitional, domain, and realizer-domain APIs.

## Main declarations

- `Weihrauch.limNatMulti`, `Weihrauch.limMulti`, `Weihrauch.isSingleValued_limNatMulti`,
  `Weihrauch.isSingleValued_limMulti`: single-valued sequential limit multi-functions on discrete
  `ℕ` and Baire space `ℕ → ℕ`.
- `Weihrauch.Problem`, `Weihrauch.Problem.nontrivial`, `Weihrauch.Problem.dom`,
  `Weihrauch.Problem.realizerDom`, `Weihrauch.Problem.mem_ρX_dom_of_mem_realizerDom`: bundled
  computational problems `(ρX, ρY, toMultifunction)`, nontriviality witness, and input and realizer
  domains.
- `Weihrauch.Problem.ofFun`, `Weihrauch.Problem.ofPartialFun`, `Weihrauch.Problem.ofPFun`,
  `Weihrauch.Problem.id`, `Weihrauch.Problem.idBaire`, `Weihrauch.Problem.idBool`,
  `Weihrauch.Problem.zeroHeadTest`, `Weihrauch.Problem.lpo`, `Weihrauch.Problem.limNat`,
  `Weihrauch.Problem.lim`: functional, identity, test, `LPO`, and sequential limit problems.
- `Weihrauch.Problem.prod`, `Weihrauch.Problem.coprod`, `Weihrauch.Problem.jump`,
  `Weihrauch.Problem.iterJump`, `Weihrauch.Problem.finParallel`, `Weihrauch.Problem.infParallel`:
  product, coproduct, Weihrauch jump, iterated jump, and finite/infinite parallelization operators.
-/

@[expose] public section

namespace Weihrauch

section LimitMultifunctions

/-- Discrete sequential limit multi-function sending `u : ℕ → ℕ` to the set of limits of `u` along
`Filter.atTop`. -/
def limNatMulti : Multifunction (ℕ → ℕ) ℕ :=
  ⟨fun u ↦ {k : ℕ | Filter.Tendsto u Filter.atTop (nhds k)}⟩

/-- Definitional unfolding of `limNatMulti`. -/
lemma limNatMulti_def :
    limNatMulti = ⟨fun u ↦ {k : ℕ | Filter.Tendsto u Filter.atTop (nhds k)}⟩ := rfl

/-- Membership characterization for `limNatMulti u`. -/
@[simp, grind =] lemma mem_limNatMulti_iff {u : ℕ → ℕ} {k : ℕ} :
    k ∈ limNatMulti u ↔ Filter.Tendsto u Filter.atTop (nhds k) := Iff.rfl

/-- The domain of `limNatMulti` consists of convergent sequences in discrete `ℕ`. -/
@[simp, grind =] theorem limNatMulti_dom :
    limNatMulti.dom = {u | ∃ k : ℕ, Filter.Tendsto u Filter.atTop (nhds k)} := rfl

/-- The discrete sequential limit multi-function `limNatMulti` is single-valued because `ℕ` is
Hausdorff. -/
theorem isSingleValued_limNatMulti : limNatMulti.IsSingleValued :=
  limNatMulti.isSingleValued_iff.mpr fun _ _ hk₁ _ hk₂ ↦ tendsto_nhds_unique hk₁ hk₂

/-- Baire-space sequential limit multi-function sending `p : ℕ → ℕ` to the set of limits of
`unpairSeq p` along `Filter.atTop`. -/
def limMulti : Multifunction (ℕ → ℕ) (ℕ → ℕ) :=
  ⟨fun p ↦ {q : ℕ → ℕ | Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q)}⟩

/-- Definitional unfolding of `limMulti`. -/
lemma limMulti_def :
    limMulti = ⟨fun p ↦ {q : ℕ → ℕ | Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q)}⟩ := rfl

/-- Membership characterization for `limMulti p`. -/
@[simp, grind =] lemma mem_limMulti_iff {p q : ℕ → ℕ} :
    q ∈ limMulti p ↔ Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q) := Iff.rfl

/-- The domain of `limMulti` consists of sequences `p` with `unpairSeq p` convergent in Baire
space. -/
@[simp, grind =] theorem limMulti_dom :
    limMulti.dom = {p | ∃ q : ℕ → ℕ, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q)} := rfl

/-- The Baire-space sequential limit multi-function `limMulti` is single-valued because `ℕ → ℕ` is
Hausdorff. -/
theorem isSingleValued_limMulti : limMulti.IsSingleValued :=
  limMulti.isSingleValued_iff.mpr fun _ _ hq₁ _ hq₂ ↦ tendsto_nhds_unique hq₁ hq₂

end LimitMultifunctions

/-- A bundled computational problem `P = (ρX, ρY, toMultifunction)` pairing partial surjective
representations of the input space `X` and output space `Y` with a partial multi-function from `X`
to `Y`. -/
@[ext] structure Problem (X Y : Type*) where
  /-- Representation of the input space `X`. -/
  ρX : Representation X
  /-- Representation of the output space `Y`. -/
  ρY : Representation Y
  /-- Underlying partial multi-function from `X` to `Y`. -/
  toMultifunction : Multifunction X Y

namespace Problem

section Core

variable {X Y : Type*}

/-- For nonempty represented spaces `(X, ρX)` and `(Y, ρY)`, `Problem X Y` is nontrivial,
witnessed by the everywhere-empty and everywhere-universal problems. -/
theorem nontrivial [Nonempty X] [Nonempty Y] (ρX : Representation X) (ρY : Representation Y) :
    Nontrivial (Problem X Y) := by
  obtain ⟨f, g, hne⟩ := exists_pair_ne (Multifunction X Y)
  exact ⟨⟨⟨ρX, ρY, f⟩, ⟨ρX, ρY, g⟩, fun h ↦ hne (congrArg Problem.toMultifunction h)⟩⟩

/-- Mathematical input domain `P.toMultifunction.dom` of a bundled problem `P`. -/
def dom (P : Problem X Y) : Set X := P.toMultifunction.dom

/-- Definitional unfolding of `P.dom`. -/
lemma dom_def (P : Problem X Y) : P.dom = P.toMultifunction.dom := rfl

/-- Simplification of `P.dom` to `P.toMultifunction.dom`. -/
@[simp, grind =] theorem dom_eq (P : Problem X Y) : P.dom = P.toMultifunction.dom := rfl

/-- Realizer domain `{u | ∃ x, P.ρX.IsName u x ∧ x ∈ P.dom}` of valid input names for `P`. -/
def realizerDom (P : Problem X Y) : Set (ℕ → ℕ) :=
  {u : ℕ → ℕ | ∃ x, P.ρX.IsName u x ∧ x ∈ P.dom}

/-- Definitional unfolding of `P.realizerDom`. -/
lemma realizerDom_def (P : Problem X Y) :
    P.realizerDom = {u : ℕ → ℕ | ∃ x, P.ρX.IsName u x ∧ x ∈ P.dom} := rfl

/-- Membership characterization for the realizer domain `P.realizerDom`. -/
@[simp, grind =] theorem mem_realizerDom_iff (P : Problem X Y) {u : ℕ → ℕ} :
    u ∈ P.realizerDom ↔ ∃ x, P.ρX.IsName u x ∧ x ∈ P.dom := Iff.rfl

/-- Every sequence in `P.realizerDom` belongs to the input representation domain `P.ρX.dom`. -/
theorem mem_ρX_dom_of_mem_realizerDom {P : Problem X Y} {u : ℕ → ℕ} (hu : u ∈ P.realizerDom) :
    u ∈ P.ρX.dom :=
  let ⟨_, hname, _⟩ := hu; hname.mem_dom

end Core

section Constructors

variable {X Y Z W : Type*}

/-- Bundled problem induced by a total map `f : X → Y` between represented spaces. -/
def ofFun (ρX : Representation X) (ρY : Representation Y) (f : X → Y) : Problem X Y :=
  ⟨ρX, ρY, Multifunction.ofFun f⟩

/-- Definitional unfolding of `ofFun ρX ρY f`. -/
lemma ofFun_def (ρX : Representation X) (ρY : Representation Y) (f : X → Y) :
    ofFun ρX ρY f = ⟨ρX, ρY, Multifunction.ofFun f⟩ := rfl

/-- Input representation of `ofFun ρX ρY f`. -/
@[simp, grind =] lemma ofFun_ρX (ρX : Representation X) (ρY : Representation Y) (f : X → Y) :
    (ofFun ρX ρY f).ρX = ρX := rfl

/-- Output representation of `ofFun ρX ρY f`. -/
@[simp, grind =] lemma ofFun_ρY (ρX : Representation X) (ρY : Representation Y) (f : X → Y) :
    (ofFun ρX ρY f).ρY = ρY := rfl

/-- Underlying multi-function of `ofFun ρX ρY f`. -/
@[simp, grind =] lemma ofFun_toMultifunction (ρX : Representation X) (ρY : Representation Y)
    (f : X → Y) : (ofFun ρX ρY f).toMultifunction = Multifunction.ofFun f := rfl

/-- The mathematical input domain of `ofFun ρX ρY f` is `Set.univ`. -/
theorem ofFun_dom (ρX : Representation X) (ρY : Representation Y) (f : X → Y) :
    (ofFun ρX ρY f).dom = Set.univ := by simp

/-- The realizer domain of `ofFun ρX ρY f` is `ρX.dom`. -/
@[simp, grind =] theorem realizerDom_ofFun (ρX : Representation X) (ρY : Representation Y)
    (f : X → Y) : (ofFun ρX ρY f).realizerDom = ρX.dom := by ext u; simp

/-- Bundled problem induced by restricting `f : X → Y` to `D : Set X`. -/
def ofPartialFun (ρX : Representation X) (ρY : Representation Y) (D : Set X) (f : X → Y) :
    Problem X Y :=
  ⟨ρX, ρY, Multifunction.ofPartialFun D f⟩

/-- Definitional unfolding of `ofPartialFun ρX ρY D f`. -/
lemma ofPartialFun_def (ρX : Representation X) (ρY : Representation Y) (D : Set X) (f : X → Y) :
    ofPartialFun ρX ρY D f = ⟨ρX, ρY, Multifunction.ofPartialFun D f⟩ := rfl

/-- Input representation of `ofPartialFun ρX ρY D f`. -/
@[simp, grind =] lemma ofPartialFun_ρX (ρX : Representation X) (ρY : Representation Y) (D : Set X)
    (f : X → Y) : (ofPartialFun ρX ρY D f).ρX = ρX := rfl

/-- Output representation of `ofPartialFun ρX ρY D f`. -/
@[simp, grind =] lemma ofPartialFun_ρY (ρX : Representation X) (ρY : Representation Y) (D : Set X)
    (f : X → Y) : (ofPartialFun ρX ρY D f).ρY = ρY := rfl

/-- Underlying multi-function of `ofPartialFun ρX ρY D f`. -/
@[simp, grind =] lemma ofPartialFun_toMultifunction (ρX : Representation X) (ρY : Representation Y)
    (D : Set X) (f : X → Y) :
    (ofPartialFun ρX ρY D f).toMultifunction = Multifunction.ofPartialFun D f := rfl

/-- The mathematical input domain of `ofPartialFun ρX ρY D f` is `D`. -/
theorem ofPartialFun_dom (ρX : Representation X) (ρY : Representation Y) (D : Set X) (f : X → Y) :
    (ofPartialFun ρX ρY D f).dom = D := by simp

/-- Characterization of the realizer domain of `ofPartialFun ρX ρY D f`. -/
theorem realizerDom_ofPartialFun (ρX : Representation X) (ρY : Representation Y) (D : Set X)
    (f : X → Y) : (ofPartialFun ρX ρY D f).realizerDom = {u | ∃ x, ρX.IsName u x ∧ x ∈ D} := by
  ext u; simp

/-- Bundled problem induced by a partial function `f : X →. Y` between represented spaces. -/
def ofPFun (ρX : Representation X) (ρY : Representation Y) (f : X →. Y) : Problem X Y :=
  ⟨ρX, ρY, Multifunction.ofPFun f⟩

/-- Definitional unfolding of `ofPFun ρX ρY f`. -/
lemma ofPFun_def (ρX : Representation X) (ρY : Representation Y) (f : X →. Y) :
    ofPFun ρX ρY f = ⟨ρX, ρY, Multifunction.ofPFun f⟩ := rfl

/-- Input representation of `ofPFun ρX ρY f`. -/
@[simp, grind =] lemma ofPFun_ρX (ρX : Representation X) (ρY : Representation Y) (f : X →. Y) :
    (ofPFun ρX ρY f).ρX = ρX := rfl

/-- Output representation of `ofPFun ρX ρY f`. -/
@[simp, grind =] lemma ofPFun_ρY (ρX : Representation X) (ρY : Representation Y) (f : X →. Y) :
    (ofPFun ρX ρY f).ρY = ρY := rfl

/-- Underlying multi-function of `ofPFun ρX ρY f`. -/
@[simp, grind =] lemma ofPFun_toMultifunction (ρX : Representation X) (ρY : Representation Y)
    (f : X →. Y) : (ofPFun ρX ρY f).toMultifunction = Multifunction.ofPFun f := rfl

/-- The mathematical input domain of `ofPFun ρX ρY f` is `f.Dom`. -/
theorem ofPFun_dom (ρX : Representation X) (ρY : Representation Y) (f : X →. Y) :
    (ofPFun ρX ρY f).dom = f.Dom := by simp

/-- Characterization of the realizer domain of `ofPFun ρX ρY f`. -/
theorem realizerDom_ofPFun (ρX : Representation X) (ρY : Representation Y) (f : X →. Y) :
    (ofPFun ρX ρY f).realizerDom = {u | ∃ x, ρX.IsName u x ∧ x ∈ f.Dom} := by ext u; simp

/-- Identity bundled problem `(ρX, ρX, id)` on a represented space `(X, ρX)`. -/
def id (ρX : Representation X) : Problem X X := ofFun ρX ρX _root_.id

/-- Definitional unfolding of `Problem.id ρX`. -/
lemma id_def (ρX : Representation X) : Problem.id ρX = ofFun ρX ρX _root_.id := rfl

/-- Input representation of `Problem.id ρX`. -/
@[simp, grind =] lemma id_ρX (ρX : Representation X) : (Problem.id ρX).ρX = ρX := rfl

/-- Output representation of `Problem.id ρX`. -/
@[simp, grind =] lemma id_ρY (ρX : Representation X) : (Problem.id ρX).ρY = ρX := rfl

/-- Underlying multi-function of `Problem.id ρX`. -/
@[simp, grind =] lemma id_toMultifunction (ρX : Representation X) :
    (Problem.id ρX).toMultifunction = Multifunction.id X := rfl

/-- The mathematical input domain of `Problem.id ρX` is `Set.univ`. -/
theorem id_dom (ρX : Representation X) : (Problem.id ρX).dom = Set.univ := by simp

/-- The realizer domain of `Problem.id ρX` is `ρX.dom`. -/
@[simp, grind =] theorem realizerDom_id (ρX : Representation X) :
    (Problem.id ρX).realizerDom = ρX.dom := realizerDom_ofFun ρX ρX _root_.id

/-- Identity problem on Baire space `(ℕ → ℕ, Representation.idBaire)`. -/
def idBaire : Problem (ℕ → ℕ) (ℕ → ℕ) := Problem.id Representation.idBaire

/-- Definitional unfolding of `idBaire`. -/
lemma idBaire_def : idBaire = Problem.id Representation.idBaire := rfl

/-- Input representation of `idBaire`. -/
@[simp, grind =] lemma idBaire_ρX : idBaire.ρX = Representation.idBaire := rfl

/-- Output representation of `idBaire`. -/
@[simp, grind =] lemma idBaire_ρY : idBaire.ρY = Representation.idBaire := rfl

/-- Underlying multi-function of `idBaire`. -/
@[simp, grind =] lemma idBaire_toMultifunction :
    idBaire.toMultifunction = Multifunction.id (ℕ → ℕ) := rfl

/-- The mathematical input domain of `idBaire` is `Set.univ`. -/
theorem idBaire_dom : Problem.idBaire.dom = Set.univ := by simp

/-- The realizer domain of `idBaire` is `Set.univ`. -/
@[simp, grind =] theorem idBaire_realizerDom : idBaire.realizerDom = Set.univ := by
  simp [idBaire_def]

/-- Identity problem on discrete `Bool` equipped with `Representation.boolRep`. -/
def idBool : Problem Bool Bool := Problem.id Representation.boolRep

/-- Definitional unfolding of `idBool`. -/
lemma idBool_def : idBool = Problem.id Representation.boolRep := rfl

/-- Input representation of `idBool`. -/
@[simp, grind =] lemma idBool_ρX : idBool.ρX = Representation.boolRep := rfl

/-- Output representation of `idBool`. -/
@[simp, grind =] lemma idBool_ρY : idBool.ρY = Representation.boolRep := rfl

/-- Underlying multi-function of `idBool`. -/
@[simp, grind =] lemma idBool_toMultifunction :
    idBool.toMultifunction = Multifunction.id Bool := rfl

/-- The mathematical input domain of `idBool` is `Set.univ`. -/
theorem idBool_dom : idBool.dom = Set.univ := by simp

/-- The realizer domain of `idBool` is `Set.univ`. -/
@[simp, grind =] theorem idBool_realizerDom : idBool.realizerDom = Set.univ := by
  simp [idBool_def]

/-- Continuous zero-head test problem sending `u : ℕ → ℕ` to `decide (u 0 = 0)`. -/
def zeroHeadTest : Problem (ℕ → ℕ) Bool :=
  ofFun Representation.idBaire Representation.boolRep (fun u ↦ decide (u 0 = 0))

/-- Definitional unfolding of `zeroHeadTest`. -/
lemma zeroHeadTest_def :
    zeroHeadTest = ofFun Representation.idBaire Representation.boolRep (fun u ↦ decide (u 0 = 0)) :=
  rfl

/-- Input representation of `zeroHeadTest`. -/
@[simp, grind =] lemma zeroHeadTest_ρX : zeroHeadTest.ρX = Representation.idBaire := rfl

/-- Output representation of `zeroHeadTest`. -/
@[simp, grind =] lemma zeroHeadTest_ρY : zeroHeadTest.ρY = Representation.boolRep := rfl

/-- Underlying multi-function of `zeroHeadTest`. -/
@[simp, grind =] lemma zeroHeadTest_toMultifunction :
    zeroHeadTest.toMultifunction = Multifunction.ofFun (fun u ↦ decide (u 0 = 0)) := rfl

/-- The mathematical input domain of `zeroHeadTest` is `Set.univ`. -/
theorem zeroHeadTest_dom : zeroHeadTest.dom = Set.univ := by simp

/-- The realizer domain of `zeroHeadTest` is `Set.univ`. -/
@[simp, grind =] theorem zeroHeadTest_realizerDom : zeroHeadTest.realizerDom = Set.univ := by
  simp [zeroHeadTest_def]

/-- Bundled problem `LPO` (Limited Principle of Omniscience) testing whether `u : ℕ → ℕ` is the
all-zero sequence via `lpoFun`. -/
noncomputable def lpo : Problem (ℕ → ℕ) Bool :=
  ofFun Representation.idBaire Representation.boolRep lpoFun

/-- Definitional unfolding of `lpo`. -/
lemma lpo_def : lpo = ofFun Representation.idBaire Representation.boolRep lpoFun := rfl

/-- Input representation of `lpo`. -/
@[simp, grind =] lemma lpo_ρX : lpo.ρX = Representation.idBaire := rfl

/-- Output representation of `lpo`. -/
@[simp, grind =] lemma lpo_ρY : lpo.ρY = Representation.boolRep := rfl

/-- Underlying multi-function of `lpo`. -/
@[simp, grind =] lemma lpo_toMultifunction : lpo.toMultifunction = Multifunction.ofFun lpoFun := rfl

/-- The mathematical input domain of `lpo` is `Set.univ`. -/
theorem lpo_dom : lpo.dom = Set.univ := by simp

/-- The realizer domain of `lpo` is `Set.univ`. -/
@[simp, grind =] theorem lpo_realizerDom : lpo.realizerDom = Set.univ := by simp [lpo_def]

/-- Discrete limit problem `Lim_ℕ` on `(ℕ → ℕ, idBaire) → (ℕ, natRep)`. -/
def limNat : Problem (ℕ → ℕ) ℕ := ⟨Representation.idBaire, Representation.natRep, limNatMulti⟩

/-- Definitional unfolding of `limNat`. -/
lemma limNat_def : limNat = ⟨Representation.idBaire, Representation.natRep, limNatMulti⟩ := rfl

/-- Input representation of `limNat`. -/
@[simp, grind =] lemma limNat_ρX : limNat.ρX = Representation.idBaire := rfl

/-- Output representation of `limNat`. -/
@[simp, grind =] lemma limNat_ρY : limNat.ρY = Representation.natRep := rfl

/-- Underlying multi-function of `limNat`. -/
@[simp, grind =] lemma limNat_toMultifunction : limNat.toMultifunction = limNatMulti := rfl

/-- The mathematical input domain of `limNat` is the set of convergent sequences in `ℕ`. -/
theorem limNat_dom : limNat.dom = {u | ∃ k : ℕ, Filter.Tendsto u Filter.atTop (nhds k)} := by simp

/-- The realizer domain of `limNat` is the set of convergent sequences in `ℕ`. -/
@[simp, grind =] theorem limNat_realizerDom :
    limNat.realizerDom = {u | ∃ k : ℕ, Filter.Tendsto u Filter.atTop (nhds k)} := by ext u; simp

/-- Baire-space sequential limit problem `Lim` on `(ℕ → ℕ, idBaire) → (ℕ → ℕ, idBaire)`. -/
def lim : Problem (ℕ → ℕ) (ℕ → ℕ) := ⟨Representation.idBaire, Representation.idBaire, limMulti⟩

/-- Definitional unfolding of `lim`. -/
lemma lim_def : lim = ⟨Representation.idBaire, Representation.idBaire, limMulti⟩ := rfl

/-- Input representation of `lim`. -/
@[simp, grind =] lemma lim_ρX : lim.ρX = Representation.idBaire := rfl

/-- Output representation of `lim`. -/
@[simp, grind =] lemma lim_ρY : lim.ρY = Representation.idBaire := rfl

/-- Underlying multi-function of `lim`. -/
@[simp, grind =] lemma lim_toMultifunction : lim.toMultifunction = limMulti := rfl

/-- The mathematical input domain of `lim` consists of sequences `p` with `unpairSeq p` convergent
in Baire space. -/
theorem lim_dom :
    lim.dom = {p | ∃ q : ℕ → ℕ, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q)} := by simp

/-- The realizer domain of `lim` consists of sequences `p` with `unpairSeq p` convergent in Baire
space. -/
@[simp, grind =] theorem lim_realizerDom :
    lim.realizerDom = {p | ∃ q : ℕ → ℕ, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q)} := by
  ext p; simp

/-- Binary Cartesian product `P.prod Q` (`P × Q`) of two bundled problems. -/
def prod (P : Problem X Y) (Q : Problem Z W) : Problem (X × Z) (Y × W) :=
  ⟨P.ρX.prod Q.ρX, P.ρY.prod Q.ρY, P.toMultifunction.prod Q.toMultifunction⟩

/-- Definitional unfolding of `P.prod Q`. -/
lemma prod_def (P : Problem X Y) (Q : Problem Z W) :
    P.prod Q = ⟨P.ρX.prod Q.ρX, P.ρY.prod Q.ρY, P.toMultifunction.prod Q.toMultifunction⟩ := rfl

/-- Input representation of `P.prod Q`. -/
@[simp, grind =] lemma prod_ρX (P : Problem X Y) (Q : Problem Z W) :
    (P.prod Q).ρX = P.ρX.prod Q.ρX := rfl

/-- Output representation of `P.prod Q`. -/
@[simp, grind =] lemma prod_ρY (P : Problem X Y) (Q : Problem Z W) :
    (P.prod Q).ρY = P.ρY.prod Q.ρY := rfl

/-- Underlying multi-function of `P.prod Q`. -/
@[simp, grind =] lemma prod_toMultifunction (P : Problem X Y) (Q : Problem Z W) :
    (P.prod Q).toMultifunction = P.toMultifunction.prod Q.toMultifunction := rfl

/-- The mathematical input domain of `P.prod Q` is `P.dom ×ˢ Q.dom`. -/
theorem prod_dom (P : Problem X Y) (Q : Problem Z W) : (P.prod Q).dom = P.dom ×ˢ Q.dom := by simp

/-- A sequence `w` belongs to `(P.prod Q).realizerDom` iff `evenSubseq w ∈ P.realizerDom` and
`oddSubseq w ∈ Q.realizerDom`. -/
@[grind =] theorem mem_prod_realizerDom_iff {P : Problem X Y} {Q : Problem Z W} {w : ℕ → ℕ} :
    w ∈ (P.prod Q).realizerDom ↔ evenSubseq w ∈ P.realizerDom ∧ oddSubseq w ∈ Q.realizerDom := by
  simp only [mem_realizerDom_iff, prod_ρX, Representation.isName_prod_iff, dom_eq,
    prod_toMultifunction, Multifunction.prod_dom, Set.mem_prod, Prod.exists]
  exact ⟨fun ⟨x, z, ⟨hx_n, hz_n⟩, hx_d, hz_d⟩ ↦ ⟨⟨x, hx_n, hx_d⟩, ⟨z, hz_n, hz_d⟩⟩,
    fun ⟨⟨x, hx_n, hx_d⟩, ⟨z, hz_n, hz_d⟩⟩ ↦ ⟨x, z, ⟨hx_n, hz_n⟩, hx_d, hz_d⟩⟩

/-- Binary coproduct `P.coprod Q` (`P ⊔ Q`) of two bundled problems. -/
def coprod (P : Problem X Y) (Q : Problem Z W) : Problem (X ⊕ Z) (Y ⊕ W) :=
  ⟨P.ρX.sum Q.ρX, P.ρY.sum Q.ρY, P.toMultifunction.coprod Q.toMultifunction⟩

/-- Definitional unfolding of `P.coprod Q`. -/
lemma coprod_def (P : Problem X Y) (Q : Problem Z W) :
    P.coprod Q = ⟨P.ρX.sum Q.ρX, P.ρY.sum Q.ρY, P.toMultifunction.coprod Q.toMultifunction⟩ := rfl

/-- Input representation of `P.coprod Q`. -/
@[simp, grind =] lemma coprod_ρX (P : Problem X Y) (Q : Problem Z W) :
    (P.coprod Q).ρX = P.ρX.sum Q.ρX := rfl

/-- Output representation of `P.coprod Q`. -/
@[simp, grind =] lemma coprod_ρY (P : Problem X Y) (Q : Problem Z W) :
    (P.coprod Q).ρY = P.ρY.sum Q.ρY := rfl

/-- Underlying multi-function of `P.coprod Q`. -/
@[simp, grind =] lemma coprod_toMultifunction (P : Problem X Y) (Q : Problem Z W) :
    (P.coprod Q).toMultifunction = P.toMultifunction.coprod Q.toMultifunction := rfl

/-- The mathematical input domain of `P.coprod Q` is `Sum.inl '' P.dom ∪ Sum.inr '' Q.dom`. -/
theorem coprod_dom (P : Problem X Y) (Q : Problem Z W) :
    (P.coprod Q).dom = Sum.inl '' P.dom ∪ Sum.inr '' Q.dom := by simp

/-- A sequence `u` belongs to `(P.coprod Q).realizerDom` iff either `u 0 = 0` and
`tailSeq u ∈ P.realizerDom`, or `u 0 = 1` and `tailSeq u ∈ Q.realizerDom`. -/
@[grind =] theorem mem_coprod_realizerDom_iff {P : Problem X Y} {Q : Problem Z W} {u : ℕ → ℕ} :
    u ∈ (P.coprod Q).realizerDom ↔
      (u 0 = 0 ∧ tailSeq u ∈ P.realizerDom) ∨ (u 0 = 1 ∧ tailSeq u ∈ Q.realizerDom) := by
  simp only [mem_realizerDom_iff, coprod_ρX, Representation.isName_sum_iff, dom_eq,
    coprod_toMultifunction, Multifunction.coprod_dom]
  constructor
  · rintro ⟨s, (⟨h0, x, hx, rfl⟩ | ⟨h1, z, hz, rfl⟩), hdom⟩
    · rcases hdom with ⟨x', hx', h_eq⟩ | ⟨z', _, h_eq⟩
      · cases Sum.inl.inj h_eq; exact Or.inl ⟨h0, x, hx, hx'⟩
      · cases h_eq
    · rcases hdom with ⟨x', _, h_eq⟩ | ⟨z', hz', h_eq⟩
      · cases h_eq
      · cases Sum.inr.inj h_eq; exact Or.inr ⟨h1, z, hz, hz'⟩
  · rintro (⟨h0, x, hx, hx_dom⟩ | ⟨h1, z, hz, hz_dom⟩)
    · exact ⟨Sum.inl x, Or.inl ⟨h0, x, hx, rfl⟩, Or.inl ⟨x, hx_dom, rfl⟩⟩
    · exact ⟨Sum.inr z, Or.inr ⟨h1, z, hz, rfl⟩, Or.inr ⟨z, hz_dom, rfl⟩⟩

/-- Weihrauch jump `P.jump` (`P'`) replacing the input representation `P.ρX` by `P.ρX.jump`. -/
noncomputable def jump (P : Problem X Y) : Problem X Y := ⟨P.ρX.jump, P.ρY, P.toMultifunction⟩

/-- Definitional unfolding of `P.jump`. -/
lemma jump_def (P : Problem X Y) : P.jump = ⟨P.ρX.jump, P.ρY, P.toMultifunction⟩ := rfl

/-- Input representation of `P.jump`. -/
@[simp, grind =] lemma jump_ρX (P : Problem X Y) : P.jump.ρX = P.ρX.jump := rfl

/-- Output representation of `P.jump`. -/
@[simp, grind =] lemma jump_ρY (P : Problem X Y) : P.jump.ρY = P.ρY := rfl

/-- Underlying multi-function of `P.jump`. -/
@[simp, grind =] lemma jump_toMultifunction (P : Problem X Y) :
    P.jump.toMultifunction = P.toMultifunction := rfl

/-- The mathematical input domain of `P.jump` equals `P.dom`. -/
theorem jump_dom (P : Problem X Y) : P.jump.dom = P.dom := rfl

/-- A sequence `p` belongs to `P.jump.realizerDom` iff `unpairSeq p` converges to some
`q ∈ P.realizerDom`. -/
@[grind =] theorem mem_jump_realizerDom_iff {P : Problem X Y} {p : ℕ → ℕ} :
    p ∈ P.jump.realizerDom ↔
      ∃ q ∈ P.realizerDom, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q) := by
  simp only [mem_realizerDom_iff, jump_ρX, Representation.isName_jump_iff, dom_eq,
    jump_toMultifunction]
  exact ⟨fun ⟨x, ⟨q, ht, hq⟩, hx⟩ ↦ ⟨q, ⟨x, hq, hx⟩, ht⟩,
    fun ⟨q, ⟨x, hq, hx⟩, ht⟩ ↦ ⟨x, ⟨q, ht, hq⟩, hx⟩⟩

/-- Iterated Weihrauch jump `iterJump n P` (`P^{(n)}`) applying `Problem.jump` `n` times. -/
noncomputable def iterJump : ℕ → Problem X Y → Problem X Y
  | 0, P => P
  | n + 1, P => (iterJump n P).jump

/-- The zeroth iterated Weihrauch jump of `P` is `P`. -/
@[simp, grind =] theorem iterJump_zero (P : Problem X Y) : iterJump 0 P = P := rfl

/-- Successor step of the iterated Weihrauch jump `iterJump (n + 1) P`. -/
@[simp, grind =] theorem iterJump_succ (n : ℕ) (P : Problem X Y) :
    iterJump (n + 1) P = (iterJump n P).jump := rfl

/-- Input representation of `iterJump n P`. -/
@[simp, grind =] theorem iterJump_ρX (n : ℕ) (P : Problem X Y) :
    (iterJump n P).ρX = Representation.iterJump n P.ρX := by
  induction n with | zero => rfl | succ n ih => simp [ih]

/-- Output representation of `iterJump n P`. -/
@[simp, grind =] theorem iterJump_ρY (n : ℕ) (P : Problem X Y) : (iterJump n P).ρY = P.ρY := by
  induction n with | zero => rfl | succ n ih => simp [ih]

/-- Underlying multi-function of `iterJump n P`. -/
@[simp, grind =] theorem iterJump_toMultifunction (n : ℕ) (P : Problem X Y) :
    (iterJump n P).toMultifunction = P.toMultifunction := by
  induction n with | zero => rfl | succ n ih => simp [ih]

/-- The mathematical input domain of `iterJump n P` equals `P.dom` for every `n : ℕ`. -/
theorem iterJump_dom (n : ℕ) (P : Problem X Y) : (iterJump n P).dom = P.dom := by simp

/-- Finite parallelization `P.finParallel` (`P*`) evaluating `P` on arbitrary-length finite tuples
`Σ n : ℕ, Fin n → X`. -/
def finParallel (P : Problem X Y) : Problem (Σ n : ℕ, Fin n → X) (Σ n : ℕ, Fin n → Y) :=
  ⟨P.ρX.finTupleSigma, P.ρY.finTupleSigma, P.toMultifunction.finParallel⟩

/-- Definitional unfolding of `P.finParallel`. -/
lemma finParallel_def (P : Problem X Y) :
    P.finParallel = ⟨P.ρX.finTupleSigma, P.ρY.finTupleSigma, P.toMultifunction.finParallel⟩ := rfl

/-- Input representation of `P.finParallel`. -/
@[simp, grind =] lemma finParallel_ρX (P : Problem X Y) :
    P.finParallel.ρX = P.ρX.finTupleSigma := rfl

/-- Output representation of `P.finParallel`. -/
@[simp, grind =] lemma finParallel_ρY (P : Problem X Y) :
    P.finParallel.ρY = P.ρY.finTupleSigma := rfl

/-- Underlying multi-function of `P.finParallel`. -/
@[simp, grind =] lemma finParallel_toMultifunction (P : Problem X Y) :
    P.finParallel.toMultifunction = P.toMultifunction.finParallel := rfl

/-- The mathematical input domain of `P.finParallel` consists of tuples whose entries all lie in
`P.dom`. -/
theorem finParallel_dom (P : Problem X Y) :
    P.finParallel.dom = {p | ∀ i : Fin p.1, p.2 i ∈ P.dom} := by simp

/-- A sequence `w` belongs to `P.finParallel.realizerDom` iff `unpairSeq (tailSeq w) i.1` belongs
to `P.realizerDom` for every `i : Fin (w 0)`. -/
@[grind =] theorem mem_finParallel_realizerDom_iff {P : Problem X Y} {w : ℕ → ℕ} :
    w ∈ P.finParallel.realizerDom ↔
      ∀ i : Fin (w 0), unpairSeq (tailSeq w) i.val ∈ P.realizerDom := by
  simp only [mem_realizerDom_iff, finParallel_ρX, Representation.isName_finTupleSigma_iff, dom_eq,
    finParallel_toMultifunction, Multifunction.finParallel_dom, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨n, x⟩, ⟨hn, hname⟩, hdom⟩ i ↦ ?_, fun hw ↦ ?_⟩
  · dsimp at hn hname hdom; subst hn; exact ⟨x i, hname i, hdom i⟩
  · choose x hx using hw; exact ⟨⟨w 0, x⟩, ⟨rfl, fun i ↦ (hx i).1⟩, fun i ↦ (hx i).2⟩

/-- Countable infinite parallelization `P.infParallel` (`P̂`) evaluating `P` coordinatewise on
`ℕ → X`. -/
def infParallel (P : Problem X Y) : Problem (ℕ → X) (ℕ → Y) :=
  ⟨P.ρX.seqRep, P.ρY.seqRep, P.toMultifunction.infParallel⟩

/-- Definitional unfolding of `P.infParallel`. -/
lemma infParallel_def (P : Problem X Y) :
    P.infParallel = ⟨P.ρX.seqRep, P.ρY.seqRep, P.toMultifunction.infParallel⟩ := rfl

/-- Input representation of `P.infParallel`. -/
@[simp, grind =] lemma infParallel_ρX (P : Problem X Y) : P.infParallel.ρX = P.ρX.seqRep := rfl

/-- Output representation of `P.infParallel`. -/
@[simp, grind =] lemma infParallel_ρY (P : Problem X Y) : P.infParallel.ρY = P.ρY.seqRep := rfl

/-- Underlying multi-function of `P.infParallel`. -/
@[simp, grind =] lemma infParallel_toMultifunction (P : Problem X Y) :
    P.infParallel.toMultifunction = P.toMultifunction.infParallel := rfl

/-- The mathematical input domain of `P.infParallel` consists of sequences whose coordinates all
lie in `P.dom`. -/
theorem infParallel_dom (P : Problem X Y) : P.infParallel.dom = {x | ∀ n, x n ∈ P.dom} := by simp

/-- A sequence `w` belongs to `P.infParallel.realizerDom` iff `unpairSeq w n ∈ P.realizerDom` for
every `n : ℕ`. -/
@[grind =] theorem mem_infParallel_realizerDom_iff {P : Problem X Y} {w : ℕ → ℕ} :
    w ∈ P.infParallel.realizerDom ↔ ∀ n, unpairSeq w n ∈ P.realizerDom := by
  simp only [mem_realizerDom_iff, infParallel_ρX, Representation.isName_seqRep_iff, dom_eq,
    infParallel_toMultifunction, Multifunction.infParallel_dom, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hname, hdom⟩ n ↦ ⟨x n, hname n, hdom n⟩, fun hw ↦ ?_⟩
  choose x hx using hw; exact ⟨x, fun n ↦ (hx n).1, fun n ↦ (hx n).2⟩

end Constructors

end Problem

end Weihrauch
