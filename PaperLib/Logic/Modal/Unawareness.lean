module

public import PaperLib.Logic.NeighborhoodModal.Syntax
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Unawareness Frames, Event Algebras, and Three-Valued Epistemic Semantics

This module develops the state-space lattice framework of unawareness introduced by Heifetz,
Meier, and Schipper (*Journal of Economic Theory*, 2006; *Games and Economic Behavior*, 2008),
connecting syntax-free event operations with Modica and Rustichini's (*Theory and Decision*, 1994;
*Games and Economic Behavior*, 1999) awareness-as-knowledge-or-known-ignorance principle and
three-valued modal-epistemic semantics (see also Schipper, *Handbook of Epistemic Logic*, 2014).

## Main declarations

- `MultiModal.Formula.atoms`, `MultiModal.Formula.finite_atoms`, `MultiModal.Formula.aware`,
  `MultiModal.Formula.unaware`: propositional atom support of multimodal formulas and the derived
  Modica–Rustichini awareness and unawareness modalities.
- `Unawareness.SpaceElem`, `Unawareness.spaceUpClosure`, `Unawareness.Frame`,
  `Unawareness.Frame.Space`, `Unawareness.Frame.spaceOf`, `Unawareness.Frame.upClosure`,
  `Unawareness.Frame.possSpace`, `Unawareness.Frame.possSpace_proj`: unawareness frames over a
  complete lattice of pairwise disjoint nonempty state spaces with surjective projections,
  generalized reflexivity, confinement, stationarity, and preservation of ignorance and knowledge,
  together with the infimum law for projected possibility spaces.
- `Unawareness.Event`, `Unawareness.Event.ofSub`, `Unawareness.Event.top`,
  `Unawareness.Event.bot`, `Unawareness.Event.neg`, `Unawareness.Event.iInf`,
  `Unawareness.Event.inf`, `Unawareness.Event.know`, `Unawareness.Event.aware`,
  `Unawareness.Event.mem_aware_iff_know_or`: upward-closed events paired with base spaces,
  syntax-free negation, arbitrary meets, knowledge, awareness, and the Modica–Rustichini event
  identity.
- `Unawareness.Structure`, `Unawareness.Structure.definedAtoms`, `Unawareness.Structure.minSpace`,
  `Unawareness.Structure.evalEvent`, `Unawareness.Structure.Satisfies`,
  `Unawareness.Structure.DefinedAt`, `Unawareness.Structure.ValidInStructure`,
  `Unawareness.ValidOnAll`, `Unawareness.exists_twoSpace_unaware_structure`: unawareness
  structures with event valuations, defined-atom sets, minimal base spaces, three-valued formula
  satisfaction, projection invariance, and a concrete two-space non-vacuity witness under standard
  Lean axioms.

## References

* Gaia Belardinelli, Rasmus K. Rendsvig, *Awareness Logic: A Kripke-based Rendition of the
  Heifetz-Meier-Schipper Model*, arXiv:2012.12982 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### Atom Support and Derived Awareness Connectives on Multimodal Formulas -/

namespace MultiModal.Formula

variable {I : Type u} {P : Type v}

/-- Set of propositional variables occurring in a multimodal formula. -/
def atoms : Formula I P → Set P
  | .bot => ∅
  | .var p => {p}
  | .neg φ => φ.atoms
  | .and φ ψ => φ.atoms ∪ ψ.atoms
  | .box _ φ => φ.atoms

theorem atoms_def (φ : Formula I P) :
    φ.atoms = match φ with
      | .bot => ∅ | .var p => {p} | .neg ψ => ψ.atoms
      | .and ψ χ => ψ.atoms ∪ χ.atoms | .box _ ψ => ψ.atoms := by cases φ <;> rfl

@[simp, grind =] theorem atoms_bot : (Formula.bot : Formula I P).atoms = ∅ := by rfl

@[simp, grind =] theorem atoms_var (p : P) : (Formula.var p : Formula I P).atoms = {p} := by rfl

@[simp, grind =] theorem atoms_neg (φ : Formula I P) : φ.neg.atoms = φ.atoms := by rfl

@[simp, grind =] theorem atoms_and (φ ψ : Formula I P) :
    (φ.and ψ).atoms = φ.atoms ∪ ψ.atoms := by rfl

@[simp, grind =] theorem atoms_box (a : I) (φ : Formula I P) :
    (Formula.box a φ).atoms = φ.atoms := by rfl

@[simp, grind =] theorem atoms_top : (Formula.top : Formula I P).atoms = ∅ := by
  rw [top_def, atoms_neg, atoms_bot]

@[simp, grind =] theorem atoms_or (φ ψ : Formula I P) :
    (φ.or ψ).atoms = φ.atoms ∪ ψ.atoms := by
  rw [or_def, atoms_neg, atoms_and, atoms_neg, atoms_neg]

@[simp, grind =] theorem atoms_imp (φ ψ : Formula I P) :
    (φ.imp ψ).atoms = φ.atoms ∪ ψ.atoms := by
  rw [imp_def, atoms_neg, atoms_and, atoms_neg]

@[simp, grind =] theorem atoms_iff (φ ψ : Formula I P) :
    (φ.iff ψ).atoms = φ.atoms ∪ ψ.atoms := by ext p; simp [iff_def]

@[simp, grind =] theorem atoms_dia (a : I) (φ : Formula I P) :
    (Formula.dia a φ).atoms = φ.atoms := by rw [dia_def, atoms_neg, atoms_box, atoms_neg]

@[simp, grind =] theorem atoms_conjList (l : List (Formula I P)) :
    (conjList l).atoms = ⋃ φ ∈ l, φ.atoms := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Every multimodal formula contains only finitely many propositional variables. -/
theorem finite_atoms (φ : Formula I P) : φ.atoms.Finite := by
  induction φ with
  | bot => exact Set.finite_empty
  | var p => exact Set.finite_singleton p
  | neg _ ih | box _ _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ih₁.union ih₂

/-- Modica–Rustichini awareness modality
$A_a \varphi := \Box_a \varphi \lor \Box_a \neg \Box_a \varphi$. -/
def aware (a : I) (φ : Formula I P) : Formula I P :=
  (Formula.box a φ).or (Formula.box a (.neg (.box a φ)))

theorem aware_def (a : I) (φ : Formula I P) :
    φ.aware a = (Formula.box a φ).or (Formula.box a (.neg (.box a φ))) := by rfl

@[simp, grind =] theorem atoms_aware (a : I) (φ : Formula I P) :
    (φ.aware a).atoms = φ.atoms := by simp [aware_def]

/-- Modica–Rustichini unawareness modality $U_a \varphi := \neg A_a \varphi$. -/
def unaware (a : I) (φ : Formula I P) : Formula I P := .neg (φ.aware a)

theorem unaware_def (a : I) (φ : Formula I P) : φ.unaware a = .neg (φ.aware a) := by rfl

@[simp, grind =] theorem atoms_unaware (a : I) (φ : Formula I P) :
    (φ.unaware a).atoms = φ.atoms := by simp [unaware_def]

end MultiModal.Formula

/-! ### Unawareness Frames -/

namespace Unawareness

/-- Member of a collection `spaces : Set (Set World)` of state spaces, carrying its own order
independent of subset inclusion `⊆` on `Set World`. -/
@[ext]
structure SpaceElem {World : Type w} (spaces : Set (Set World)) : Type w where
  /-- Underlying state-space subset of `World`. -/
  val : Set World
  /-- Membership witness `val ∈ spaces`. -/
  property : val ∈ spaces

namespace SpaceElem

/-- Coercion of a state space in `SpaceElem spaces` to `Set World`. -/
instance instCoeOut {World : Type w} {spaces : Set (Set World)} :
    CoeOut (SpaceElem spaces) (Set World) := ⟨SpaceElem.val⟩

/-- Coercion of a state space in `SpaceElem spaces` to its world subtype `↥S.val`. -/
instance instCoeSort {World : Type w} {spaces : Set (Set World)} :
    CoeSort (SpaceElem spaces) (Type w) := ⟨fun S ↦ ↥S.val⟩

@[simp] theorem coe_mk {World : Type w} {spaces : Set (Set World)} (s : Set World)
    (hs : s ∈ spaces) : ((⟨s, hs⟩ : SpaceElem spaces) : Set World) = s := by rfl

end SpaceElem

/-- Upward projection closure $D^\uparrow$ of a subset $D \subseteq S$ across all richer state
spaces $S' \ge S$ along a family of projections. -/
def spaceUpClosure {World : Type w} (spaces : Set (Set World))
    [CompleteLattice (SpaceElem spaces)]
    (proj : ∀ {S S' : SpaceElem spaces}, S ≤ S' → S' → S) (D : Set World) : Set World :=
  { w : World | ∃ (S S' : SpaceElem spaces) (hle : S ≤ S') (hw : w ∈ (S' : Set World)),
      D ⊆ (S : Set World) ∧ (proj hle ⟨w, hw⟩ : World) ∈ D }

theorem spaceUpClosure_def {World : Type w} (spaces : Set (Set World))
    [CompleteLattice (SpaceElem spaces)]
    (proj : ∀ {S S' : SpaceElem spaces}, S ≤ S' → S' → S) (D : Set World) :
    spaceUpClosure spaces proj D =
      { w : World | ∃ (S S' : SpaceElem spaces) (hle : S ≤ S') (hw : w ∈ (S' : Set World)),
          D ⊆ (S : Set World) ∧ (proj hle ⟨w, hw⟩ : World) ∈ D } := by rfl

@[simp, grind =] theorem mem_spaceUpClosure_iff {World : Type w} {spaces : Set (Set World)}
    [CompleteLattice (SpaceElem spaces)]
    {proj : ∀ {S S' : SpaceElem spaces}, S ≤ S' → S' → S} {D : Set World} {w : World} :
    w ∈ spaceUpClosure spaces proj D ↔
      ∃ (S S' : SpaceElem spaces) (hle : S ≤ S') (hw : w ∈ (S' : Set World)),
        D ⊆ (S : Set World) ∧ (proj hle ⟨w, hw⟩ : World) ∈ D := by rfl

/-- A Heifetz–Meier–Schipper *unawareness frame* for agent set `Ag`, consisting of a complete
lattice of pairwise disjoint nonempty state spaces partitioning `World`, surjective functorial
projections from richer to coarser spaces, and agent possibility correspondences satisfying
confinement, generalized reflexivity, stationarity, and projections preserve ignorance and
knowledge. -/
structure Frame (Ag : Type u) : Type (max u (w + 1)) where
  /-- Underlying carrier of subjective states across all state spaces. -/
  World : Type w
  /-- Collection of state spaces partitioning `World`. -/
  spaces : Set (Set World)
  /-- Complete lattice order on state spaces ordering spaces by expressive richness. -/
  [instCompleteLattice : CompleteLattice (SpaceElem spaces)]
  /-- Every state space in `spaces` is nonempty. -/
  spaces_nonempty : ∀ S : SpaceElem spaces, (S : Set World).Nonempty
  /-- Distinct state spaces in `spaces` are disjoint. -/
  spaces_pairwiseDisjoint : spaces.PairwiseDisjoint id
  /-- The state spaces cover all of `World`. -/
  sUnion_spaces : ⋃₀ spaces = Set.univ
  /-- Coarser state spaces have cardinality at most that of richer state spaces. -/
  card_le_of_le : ∀ {S S' : SpaceElem spaces}, S ≤ S' → Cardinal.mk S ≤ Cardinal.mk S'
  /-- Surjective state projection $r^S_{S'} : S' \to S$ for $S \le S'$. -/
  proj : ∀ {S S' : SpaceElem spaces}, S ≤ S' → S' → S
  /-- Every projection $r^S_{S'}$ is surjective. -/
  proj_surjective : ∀ {S S' : SpaceElem spaces} (h : S ≤ S'), Function.Surjective (proj h)
  /-- Projecting a space onto itself is the identity map. -/
  proj_refl : ∀ (S : SpaceElem spaces), proj (le_refl S) = id
  /-- Projections compose functorially across $S \le S' \le S''$. -/
  proj_comp : ∀ {S S' S'' : SpaceElem spaces} (h₁ : S ≤ S') (h₂ : S' ≤ S''),
    proj (le_trans h₁ h₂) = proj h₁ ∘ proj h₂
  /-- Possibility correspondence $\Pi_a : \mathrm{World} \to \mathcal{P}(\mathrm{World})$. -/
  poss : Ag → World → Set World
  /-- Confinement: for $w \in S'$, $\Pi_a(w)$ is contained in some space $S \le S'$. -/
  confinement : ∀ (a : Ag) {S' : SpaceElem spaces} {w : World},
    w ∈ (S' : Set World) → ∃ S ≤ S', poss a w ⊆ (S : Set World)
  /-- Generalized reflexivity: every state lies in the upward closure of its possibility set. -/
  gen_refl : ∀ (a : Ag) (w : World), w ∈ spaceUpClosure spaces proj (poss a w)
  /-- Stationarity: $w' \in \Pi_a(w)$ implies $\Pi_a(w') = \Pi_a(w)$. -/
  stationarity : ∀ (a : Ag) {w w' : World}, w' ∈ poss a w → poss a w' = poss a w
  /-- Projections preserve ignorance:
  $(\Pi_a(w))^\uparrow \subseteq (\Pi_a(r^S_{S'}(w)))^\uparrow$. -/
  proj_preserve_ignorance : ∀ (a : Ag) {S S' : SpaceElem spaces} (h : S ≤ S') (w : S'),
    spaceUpClosure spaces proj (poss a w) ⊆ spaceUpClosure spaces proj (poss a (proj h w))
  /-- Projections preserve knowledge: when $\Pi_a(w) \subseteq S'$ for $S \le S' \le S''$,
  $r^S_{S'}(\Pi_a(w)) = \Pi_a(r^S_{S''}(w))$. -/
  proj_preserve_knowledge : ∀ (a : Ag) {S S' S'' : SpaceElem spaces} (h₁ : S ≤ S') (h₂ : S' ≤ S'')
    (w : S''), poss a w ⊆ (S' : Set World) →
    Subtype.val '' (proj h₁ '' {x : S' | (x : World) ∈ poss a w}) =
      poss a (proj (le_trans h₁ h₂) w)

attribute [instance] Frame.instCompleteLattice

namespace Frame

variable {Ag : Type u}

/-- Type of state spaces of an unawareness frame `F`. -/
abbrev Space (F : Frame.{u, w} Ag) : Type w := SpaceElem F.spaces

/-- Every unawareness frame has a nonempty world carrier. -/
instance instNonemptyWorld (F : Frame.{u, w} Ag) : Nonempty F.World :=
  let ⟨w, _⟩ := F.spaces_nonempty ⊤; ⟨w⟩

private lemma eq_of_mem_of_mem {F : Frame.{u, w} Ag} {S₁ S₂ : F.Space} {w : F.World}
    (h₁ : w ∈ (S₁ : Set F.World)) (h₂ : w ∈ (S₂ : Set F.World)) : S₁ = S₂ := by
  apply SpaceElem.ext; by_contra hne
  exact Set.disjoint_left.mp (F.spaces_pairwiseDisjoint S₁.property S₂.property hne) h₁ h₂

private lemma exists_mem_space (F : Frame.{u, w} Ag) (w : F.World) :
    ∃ S : F.Space, w ∈ (S : Set F.World) := by
  have hw : w ∈ ⋃₀ F.spaces := F.sUnion_spaces.symm ▸ Set.mem_univ w
  rcases Set.mem_sUnion.mp hw with ⟨S, hS, hwS⟩
  exact ⟨⟨S, hS⟩, hwS⟩

/-- The unique state space $S(w) \in \mathcal{S}$ containing a world $w$. -/
noncomputable def spaceOf (F : Frame.{u, w} Ag) (w : F.World) : F.Space :=
  Classical.choose (exists_mem_space F w)

/-- Every world belongs to its assigned state space `F.spaceOf w`. -/
theorem mem_spaceOf (F : Frame.{u, w} Ag) (w : F.World) : w ∈ (F.spaceOf w : Set F.World) :=
  Classical.choose_spec (exists_mem_space F w)

/-- Uniqueness characterization of `F.spaceOf w` via membership. -/
theorem spaceOf_eq_iff {F : Frame.{u, w} Ag} {w : F.World} {S : F.Space} :
    F.spaceOf w = S ↔ w ∈ (S : Set F.World) :=
  ⟨fun h ↦ h ▸ F.mem_spaceOf w, fun hw ↦ eq_of_mem_of_mem (F.mem_spaceOf w) hw⟩

@[simp, grind =] theorem spaceOf_coe {F : Frame.{u, w} Ag} {S : F.Space} (x : S) :
    F.spaceOf x = S := F.spaceOf_eq_iff.mpr x.property

/-- Upward projection closure $D^\uparrow$ of $D \subseteq \mathrm{World}$ in frame `F`. -/
def upClosure (F : Frame.{u, w} Ag) (D : Set F.World) : Set F.World :=
  spaceUpClosure F.spaces F.proj D

theorem upClosure_def (F : Frame.{u, w} Ag) (D : Set F.World) :
    F.upClosure D = spaceUpClosure F.spaces F.proj D := by rfl

@[simp, grind =] theorem upClosure_empty (F : Frame.{u, w} Ag) : F.upClosure ∅ = ∅ := by
  ext w; simp [upClosure_def]

private lemma mem_upClosure_coe_iff {F : Frame.{u, w} Ag} {S : F.Space} {D : Set F.World}
    (hD : D ⊆ (S : Set F.World)) {S' : F.Space} (x : S') :
    (x : F.World) ∈ F.upClosure D ↔ ∃ h : S ≤ S', (F.proj h x : F.World) ∈ D := by
  rw [upClosure_def, mem_spaceUpClosure_iff]
  refine ⟨?_, fun ⟨h, hx⟩ ↦ ⟨S, S', h, x.property, hD, hx⟩⟩
  rintro ⟨S₁, S₁', hle, hw, hDS₁, hmem⟩
  have hS : S₁ = S := eq_of_mem_of_mem (hDS₁ hmem) (hD hmem)
  have hS' : S₁' = S' := eq_of_mem_of_mem hw x.property
  subst hS hS'; exact ⟨hle, hmem⟩

/-- For $D \subseteq S$, $w \in D^\uparrow$ iff $S \le S(w)$ and the projection of $w$ to $S$
lies in $D$. -/
theorem mem_upClosure_of_subset {F : Frame.{u, w} Ag} {S : F.Space} {D : Set F.World}
    (hD : D ⊆ (S : Set F.World)) {w : F.World} :
    w ∈ F.upClosure D ↔
      ∃ h : S ≤ F.spaceOf w, (F.proj h ⟨w, F.mem_spaceOf w⟩ : F.World) ∈ D :=
  mem_upClosure_coe_iff hD ⟨w, F.mem_spaceOf w⟩

/-- Recovering a base subset $D \subseteq S$ by intersecting $D^\uparrow$ with $S$. -/
theorem upClosure_inter_space {F : Frame.{u, w} Ag} {S : F.Space} {D : Set F.World}
    (hD : D ⊆ (S : Set F.World)) : F.upClosure D ∩ (S : Set F.World) = D := by
  ext w; constructor
  · rintro ⟨hw, hwS⟩
    rcases (mem_upClosure_coe_iff hD ⟨w, hwS⟩).mp hw with ⟨hle, hmem⟩
    have hrefl : F.proj hle ⟨w, hwS⟩ = ⟨w, hwS⟩ := congrFun (F.proj_refl S) ⟨w, hwS⟩
    rwa [hrefl] at hmem
  · intro hwD
    have hwS : w ∈ (S : Set F.World) := hD hwD
    refine ⟨(mem_upClosure_coe_iff hD ⟨w, hwS⟩).mpr ⟨le_refl S, ?_⟩, hwS⟩
    have hrefl : F.proj (le_refl S) ⟨w, hwS⟩ = ⟨w, hwS⟩ := congrFun (F.proj_refl S) ⟨w, hwS⟩
    rwa [hrefl]

/-- Membership in the upward closure of a state space $S$ characterizes $S \le S(w)$. -/
theorem mem_upClosure_space_iff {F : Frame.{u, w} Ag} {S : F.Space} {w : F.World} :
    w ∈ F.upClosure (S : Set F.World) ↔ S ≤ F.spaceOf w := by
  rw [F.mem_upClosure_of_subset Set.Subset.rfl]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, (F.proj h ⟨w, F.mem_spaceOf w⟩).property⟩⟩

/-- The upward closure of the coarsest state space $\bot$ is the entire world carrier. -/
theorem upClosure_bot (F : Frame.{u, w} Ag) :
    F.upClosure ((⊥ : F.Space) : Set F.World) = Set.univ := by
  ext w; simp [F.mem_upClosure_space_iff]

/-- Every subset $D \subseteq S$ is contained in its upward closure $D^\uparrow$. -/
theorem subset_upClosure {F : Frame.{u, w} Ag} {S : F.Space} {D : Set F.World}
    (hD : D ⊆ (S : Set F.World)) : D ⊆ F.upClosure D := fun _ hw ↦ by
  rw [← F.upClosure_inter_space hD] at hw; exact hw.1

/-- Re-closing the base trace $D^\uparrow \cap S$ reproduces $D^\uparrow$ when $D \subseteq S$. -/
theorem upClosure_idem {F : Frame.{u, w} Ag} {S : F.Space} {D : Set F.World}
    (hD : D ⊆ (S : Set F.World)) :
    F.upClosure (F.upClosure D ∩ (S : Set F.World)) = F.upClosure D := by
  rw [F.upClosure_inter_space hD]

/-- Every possibility set $\Pi_a(w)$ is nonempty by generalized reflexivity. -/
theorem poss_nonempty (F : Frame.{u, w} Ag) (a : Ag) (w : F.World) :
    (F.poss a w).Nonempty := by
  rcases mem_spaceUpClosure_iff.mp (F.gen_refl a w) with ⟨_, _, hle, hw, _, hmem⟩
  exact ⟨(F.proj hle ⟨w, hw⟩ : F.World), hmem⟩

/-- The unique state space $S(\Pi_a(w))$ containing the possibility set $\Pi_a(w)$. -/
noncomputable def possSpace (F : Frame.{u, w} Ag) (a : Ag) (w : F.World) : F.Space :=
  Classical.choose (F.confinement a (F.mem_spaceOf w))

/-- Confinement bound $S(\Pi_a(w)) \le S(w)$ on the possibility space. -/
theorem possSpace_le_spaceOf (F : Frame.{u, w} Ag) (a : Ag) (w : F.World) :
    F.possSpace a w ≤ F.spaceOf w :=
  (Classical.choose_spec (F.confinement a (F.mem_spaceOf w))).1

/-- Every possibility set $\Pi_a(w)$ is contained in `F.possSpace a w`. -/
theorem poss_subset_possSpace (F : Frame.{u, w} Ag) (a : Ag) (w : F.World) :
    F.poss a w ⊆ (F.possSpace a w : Set F.World) :=
  (Classical.choose_spec (F.confinement a (F.mem_spaceOf w))).2

/-- Characterization of `F.possSpace a w` as the unique space containing `F.poss a w`. -/
theorem possSpace_eq_iff {F : Frame.{u, w} Ag} {a : Ag} {w : F.World} {S : F.Space} :
    F.possSpace a w = S ↔ F.poss a w ⊆ (S : Set F.World) := by
  refine ⟨fun h ↦ h ▸ F.poss_subset_possSpace a w, fun hS ↦ ?_⟩
  obtain ⟨u, hu⟩ := F.poss_nonempty a w
  exact eq_of_mem_of_mem (F.poss_subset_possSpace a w hu) (hS hu)

/-- Generalized reflexivity in projected form: the projection of $w$ onto `F.possSpace a w`
belongs to `F.poss a w`. -/
theorem mem_poss_proj_self (F : Frame.{u, w} Ag) (a : Ag) (w : F.World) :
    (F.proj (F.possSpace_le_spaceOf a w) ⟨w, F.mem_spaceOf w⟩ : F.World) ∈ F.poss a w := by
  have hgen : w ∈ F.upClosure (F.poss a w) := F.gen_refl a w
  rcases (F.mem_upClosure_of_subset (F.poss_subset_possSpace a w)).mp hgen with ⟨_, hmem⟩
  exact hmem

/-- Stationarity preserves the possibility space along epistemically accessible states. -/
theorem possSpace_eq_of_mem_poss {F : Frame.{u, w} Ag} {a : Ag} {w w' : F.World}
    (h : w' ∈ F.poss a w) : F.possSpace a w' = F.possSpace a w :=
  F.possSpace_eq_iff.mpr (F.stationarity a h ▸ F.poss_subset_possSpace a w)

private lemma possSpace_proj_le (F : Frame.{u, w} Ag) (a : Ag) {S S' : F.Space}
    (h : S ≤ S') (w : S') : F.possSpace a (F.proj h w) ≤ F.possSpace a w := by
  obtain ⟨u, hu⟩ := F.poss_nonempty a w
  have hu_space : F.spaceOf u = F.possSpace a w :=
    F.spaceOf_eq_iff.mpr (F.poss_subset_possSpace a w hu)
  have hu_up : u ∈ F.upClosure (F.poss a (F.proj h w)) :=
    F.proj_preserve_ignorance a h w (F.subset_upClosure (F.poss_subset_possSpace a w) hu)
  rcases (F.mem_upClosure_of_subset (F.poss_subset_possSpace a (F.proj h w))).mp hu_up with
    ⟨hle, _⟩
  exact hu_space ▸ hle

/-- Projecting a state $w \in S'$ to $S \le S'$ meets the agent's possibility space with $S$:
$S(\Pi_a(r^S_{S'}(w))) = S(\Pi_a(w)) \sqcap S$. -/
theorem possSpace_proj (F : Frame.{u, w} Ag) (a : Ag) {S S' : F.Space} (h : S ≤ S') (w : S') :
    F.possSpace a (F.proj h w) = F.possSpace a w ⊓ S := by
  apply le_antisymm
  · exact le_inf (F.possSpace_proj_le a h w)
      ((F.possSpace_le_spaceOf a (F.proj h w)).trans_eq (F.spaceOf_coe (F.proj h w)))
  · let T : F.Space := F.possSpace a w ⊓ S
    have hT_poss : T ≤ F.possSpace a w := inf_le_left
    have hT_S : T ≤ S := inf_le_right
    have hposs_S' : F.possSpace a w ≤ S' :=
      (F.possSpace_le_spaceOf a w).trans_eq (F.spaceOf_coe w)
    have hppk := F.proj_preserve_knowledge a hT_poss hposs_S' w (F.poss_subset_possSpace a w)
    have hcomp : F.proj (le_trans hT_poss hposs_S') w = F.proj hT_S (F.proj h w) :=
      congrFun (F.proj_comp hT_S h) w
    have hsub_T : F.poss a (F.proj hT_S (F.proj h w)) ⊆ (T : Set F.World) := by
      rw [← hcomp, ← hppk]; rintro _ ⟨y, _, rfl⟩; exact y.property
    exact (F.possSpace_eq_iff.mpr hsub_T).symm.trans_le (F.possSpace_proj_le a hT_S (F.proj h w))

end Frame

/-! ### Syntax-Free Events and Modica–Rustichini Event Operations -/

/-- An *event* in an unawareness frame `F` is a pair `(carrier, space)` whose `carrier` is the
upward projection closure of a subset of its base `space`. -/
@[ext]
structure Event {Ag : Type u} (F : Frame.{u, w} Ag) : Type w where
  /-- Upward-closed set of states at which the event obtains. -/
  carrier : Set F.World
  /-- Base state space in which the event is natively expressed. -/
  space : F.Space
  /-- Witness that `carrier` is the upward closure of a subset of `space`. -/
  eq_upClosure : ∃ D ⊆ (space : Set F.World), carrier = F.upClosure D

namespace Event

variable {Ag : Type u} {F : Frame.{u, w} Ag}

/-- Membership of worlds in an unawareness event via its `carrier` set. -/
instance instMembershipEvent : Membership F.World (Event F) := ⟨fun E w ↦ w ∈ E.carrier⟩

theorem mem_iff {E : Event F} {w : F.World} : w ∈ E ↔ w ∈ E.carrier := by rfl

@[simp, grind =] theorem mem_carrier {E : Event F} {w : F.World} :
    w ∈ E.carrier ↔ w ∈ E := by rfl

/-- Every event is the upward closure of the trace of its carrier on its base space. -/
theorem carrier_eq_upClosure_inter (E : Event F) :
    E.carrier = F.upClosure (E.carrier ∩ (E.space : Set F.World)) := by
  rcases E.eq_upClosure with ⟨D, hD, hcar⟩
  rw [hcar, F.upClosure_idem hD]

private lemma mem_coe_iff (E : Event F) {S' : F.Space} (x : S') :
    (x : F.World) ∈ E ↔ ∃ h : E.space ≤ S', (F.proj h x : F.World) ∈ E := by
  rw [← mem_carrier, E.carrier_eq_upClosure_inter,
    Frame.mem_upClosure_coe_iff Set.inter_subset_right]
  exact ⟨fun ⟨h, hx⟩ ↦ ⟨h, hx.1⟩, fun ⟨h, hx⟩ ↦ ⟨h, hx, (F.proj h x).property⟩⟩

/-- A world $w$ belongs to an event $E$ iff $E.\mathrm{space} \le S(w)$ and the projection of $w$
to $E.\mathrm{space}$ belongs to $E$. -/
theorem mem_iff_proj_mem (E : Event F) {w : F.World} :
    w ∈ E ↔ ∃ h : E.space ≤ F.spaceOf w, (F.proj h ⟨w, F.mem_spaceOf w⟩ : F.World) ∈ E :=
  E.mem_coe_iff ⟨w, F.mem_spaceOf w⟩

/-- Membership $w \in E$ forces the base space of $E$ to be no richer than $S(w)$. -/
theorem space_le_spaceOf_of_mem {E : Event F} {w : F.World} (hw : w ∈ E) :
    E.space ≤ F.spaceOf w := (E.mem_iff_proj_mem.mp hw).1

private lemma proj_mem_iff (E : Event F) {S₁ S₂ : F.Space} (h₁ : E.space ≤ S₁) (h₂ : S₁ ≤ S₂)
    (x : S₂) : (F.proj h₂ x : F.World) ∈ E ↔ (x : F.World) ∈ E := by
  rw [E.mem_coe_iff (F.proj h₂ x), E.mem_coe_iff x]
  have hcomp : F.proj (le_trans h₁ h₂) x = F.proj h₁ (F.proj h₂ x) :=
    congrFun (F.proj_comp h₁ h₂) x
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨le_trans h₁ h₂, hcomp.symm ▸ hx⟩, fun ⟨_, hx⟩ ↦ ⟨h₁, hcomp ▸ hx⟩⟩

/-- Event generated by a subset $D \subseteq S$ of a base state space $S$. -/
def ofSub (F : Frame.{u, w} Ag) (S : F.Space) (D : Set F.World)
    (hD : D ⊆ (S : Set F.World)) : Event F :=
  ⟨F.upClosure D, S, ⟨D, hD, rfl⟩⟩

theorem ofSub_def (F : Frame.{u, w} Ag) (S : F.Space) (D : Set F.World)
    (hD : D ⊆ (S : Set F.World)) : ofSub F S D hD = ⟨F.upClosure D, S, ⟨D, hD, rfl⟩⟩ := by rfl

@[simp, grind =] theorem ofSub_space (F : Frame.{u, w} Ag) (S : F.Space) (D : Set F.World)
    (hD : D ⊆ (S : Set F.World)) : (ofSub F S D hD).space = S := by rfl

@[simp, grind =] theorem mem_ofSub_iff {S : F.Space} {D : Set F.World}
    {hD : D ⊆ (S : Set F.World)} {w : F.World} : w ∈ ofSub F S D hD ↔ w ∈ F.upClosure D := by rfl

/-- Vacuous tautological event $(\mathrm{World}, \bot)$. -/
def top (F : Frame.{u, w} Ag) : Event F :=
  ⟨Set.univ, ⊥, ⟨((⊥ : F.Space) : Set F.World), Set.Subset.rfl, F.upClosure_bot.symm⟩⟩

theorem top_def (F : Frame.{u, w} Ag) :
    top F =
      ⟨Set.univ, ⊥, ⟨((⊥ : F.Space) : Set F.World), Set.Subset.rfl, F.upClosure_bot.symm⟩⟩ :=
  by rfl

@[simp, grind =] theorem top_space (F : Frame.{u, w} Ag) : (top F).space = ⊥ := by rfl

@[simp] theorem mem_top (w : F.World) : w ∈ top F := by trivial

/-- Contradictory empty event $(\emptyset, \bot)$ with minimal base space $\bot$. -/
def bot (F : Frame.{u, w} Ag) : Event F :=
  ⟨∅, ⊥, ⟨∅, Set.empty_subset _, F.upClosure_empty.symm⟩⟩

theorem bot_def (F : Frame.{u, w} Ag) :
    bot F = ⟨∅, ⊥, ⟨∅, Set.empty_subset _, F.upClosure_empty.symm⟩⟩ := by rfl

@[simp, grind =] theorem bot_space (F : Frame.{u, w} Ag) : (bot F).space = ⊥ := by rfl

@[simp] theorem not_mem_bot (w : F.World) : w ∉ bot F := by
  change w ∉ (∅ : Set F.World); exact Set.notMem_empty w

/-- Syntax-free event negation $\neg E := ((S \setminus E)^\uparrow, S)$ where
$S = E.\mathrm{space}$. -/
def neg (E : Event F) : Event F :=
  ⟨F.upClosure ((E.space : Set F.World) \ E.carrier), E.space,
    ⟨(E.space : Set F.World) \ E.carrier, Set.sdiff_subset, rfl⟩⟩

theorem neg_def (E : Event F) :
    E.neg = ⟨F.upClosure ((E.space : Set F.World) \ E.carrier), E.space,
      ⟨(E.space : Set F.World) \ E.carrier, Set.sdiff_subset, rfl⟩⟩ := by rfl

@[simp, grind =] theorem neg_space (E : Event F) : E.neg.space = E.space := by rfl

/-- Event negation holds at $w$ iff $E$ is expressible in $S(w)$ and $w \notin E$. -/
@[simp, grind =] theorem mem_neg_iff {E : Event F} {w : F.World} :
    w ∈ E.neg ↔ E.space ≤ F.spaceOf w ∧ w ∉ E := by
  change w ∈ F.upClosure ((E.space : Set F.World) \ E.carrier) ↔ _
  rw [F.mem_upClosure_of_subset Set.sdiff_subset, E.mem_iff_proj_mem]
  exact ⟨fun ⟨h, _, hnot⟩ ↦ ⟨h, fun ⟨_, hmem⟩ ↦ hnot hmem⟩,
    fun ⟨h, hnot⟩ ↦ ⟨h, (F.proj h ⟨w, F.mem_spaceOf w⟩).property, fun hmem ↦ hnot ⟨h, hmem⟩⟩⟩

/-- The union of an event and its event negation equals the upward closure of its base space. -/
theorem carrier_union_neg_carrier (E : Event F) :
    E.carrier ∪ E.neg.carrier = F.upClosure (E.space : Set F.World) := by
  ext w
  rw [Set.mem_union, mem_carrier, mem_carrier, mem_neg_iff, F.mem_upClosure_space_iff]
  exact ⟨fun h ↦ h.elim E.space_le_spaceOf_of_mem And.left,
    fun h ↦ (Classical.em (w ∈ E)).elim Or.inl fun hnot ↦ Or.inr ⟨h, hnot⟩⟩

/-- Indexed conjunction $\bigsqcap_i E_i = (\bigcap_i E_i, \bigsqcup_i S(E_i))$ over `Sort*`. -/
def iInf {ι : Sort*} (Es : ι → Event F) : Event F where
  carrier := ⋂ i, (Es i).carrier
  space := ⨆ i, (Es i).space
  eq_upClosure := by
    refine ⟨(⋂ i, (Es i).carrier) ∩ ((⨆ i, (Es i).space : F.Space) : Set F.World),
      Set.inter_subset_right, ?_⟩
    ext w; rw [Frame.mem_upClosure_of_subset Set.inter_subset_right]
    simp only [Set.mem_iInter, mem_carrier, Set.mem_inter_iff]
    refine ⟨fun hall ↦ ?_, fun ⟨hle, hproj, _⟩ i ↦
      ((Es i).proj_mem_iff (le_iSup (fun j ↦ (Es j).space) i) hle ⟨w, F.mem_spaceOf w⟩).mp
        (hproj i)⟩
    have hle : (⨆ i, (Es i).space) ≤ F.spaceOf w :=
      iSup_le fun i ↦ (Es i).space_le_spaceOf_of_mem (hall i)
    exact ⟨hle, fun i ↦ ((Es i).proj_mem_iff (le_iSup (fun j ↦ (Es j).space) i) hle
      ⟨w, F.mem_spaceOf w⟩).mpr (hall i), (F.proj hle ⟨w, F.mem_spaceOf w⟩).property⟩

theorem iInf_def {ι : Sort*} (Es : ι → Event F) :
    (Event.iInf Es).carrier = (⋂ i, (Es i).carrier) ∧
      (Event.iInf Es).space = ⨆ i, (Es i).space := by exact ⟨rfl, rfl⟩

@[simp, grind =] theorem iInf_space {ι : Sort*} (Es : ι → Event F) :
    (Event.iInf Es).space = ⨆ i, (Es i).space := by rfl

@[simp, grind =] theorem mem_iInf_iff {ι : Sort*} {Es : ι → Event F} {w : F.World} :
    w ∈ Event.iInf Es ↔ ∀ i, w ∈ Es i := by
  change w ∈ ⋂ i, (Es i).carrier ↔ _; simp

/-- Binary event conjunction $E_1 \sqcap E_2 = (E_1 \cap E_2, S(E_1) \sqcup S(E_2))$. -/
def inf (E₁ E₂ : Event F) : Event F where
  carrier := E₁.carrier ∩ E₂.carrier
  space := E₁.space ⊔ E₂.space
  eq_upClosure := by
    refine ⟨(E₁.carrier ∩ E₂.carrier) ∩ ((E₁.space ⊔ E₂.space : F.Space) : Set F.World),
      Set.inter_subset_right, ?_⟩
    ext w; rw [Frame.mem_upClosure_of_subset Set.inter_subset_right]
    simp only [Set.mem_inter_iff, mem_carrier]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨hle, ⟨h₁, h₂⟩, _⟩ ↦
      ⟨(E₁.proj_mem_iff le_sup_left hle ⟨w, F.mem_spaceOf w⟩).mp h₁,
        (E₂.proj_mem_iff le_sup_right hle ⟨w, F.mem_spaceOf w⟩).mp h₂⟩⟩
    have hle : E₁.space ⊔ E₂.space ≤ F.spaceOf w :=
      sup_le (E₁.space_le_spaceOf_of_mem h₁) (E₂.space_le_spaceOf_of_mem h₂)
    exact ⟨hle, ⟨(E₁.proj_mem_iff le_sup_left hle ⟨w, F.mem_spaceOf w⟩).mpr h₁,
      (E₂.proj_mem_iff le_sup_right hle ⟨w, F.mem_spaceOf w⟩).mpr h₂⟩,
      (F.proj hle ⟨w, F.mem_spaceOf w⟩).property⟩

theorem inf_def (E₁ E₂ : Event F) :
    (E₁.inf E₂).carrier = E₁.carrier ∩ E₂.carrier ∧
      (E₁.inf E₂).space = E₁.space ⊔ E₂.space := by exact ⟨rfl, rfl⟩

@[simp, grind =] theorem inf_space (E₁ E₂ : Event F) :
    (E₁.inf E₂).space = E₁.space ⊔ E₂.space := by rfl

@[simp, grind =] theorem mem_inf_iff {E₁ E₂ : Event F} {w : F.World} :
    w ∈ E₁.inf E₂ ↔ w ∈ E₁ ∧ w ∈ E₂ := by rfl

/-- Syntax-free knowledge operator $K_a(E) := (\{w \mid \Pi_a(w) \subseteq E\}, S(E))$. -/
def know (a : Ag) (E : Event F) : Event F where
  carrier := { w : F.World | F.poss a w ⊆ E.carrier }
  space := E.space
  eq_upClosure := by
    refine ⟨{ w : F.World | F.poss a w ⊆ E.carrier } ∩ (E.space : Set F.World),
      Set.inter_subset_right, ?_⟩
    ext w; rw [Frame.mem_upClosure_of_subset Set.inter_subset_right]
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    let x : F.spaceOf w := ⟨w, F.mem_spaceOf w⟩
    constructor
    · intro hposs
      obtain ⟨u, hu⟩ := F.poss_nonempty a w
      have hu_space : F.spaceOf u = F.possSpace a w :=
        F.spaceOf_eq_iff.mpr (F.poss_subset_possSpace a w hu)
      have h₁ : E.space ≤ F.possSpace a w :=
        hu_space ▸ E.space_le_spaceOf_of_mem (hposs hu)
      have h₂ : F.possSpace a w ≤ F.spaceOf w := F.possSpace_le_spaceOf a w
      refine ⟨le_trans h₁ h₂, ?_, (F.proj (le_trans h₁ h₂) x).property⟩
      rw [← F.proj_preserve_knowledge a h₁ h₂ x (F.poss_subset_possSpace a w)]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (E.proj_mem_iff (le_refl E.space) h₁ y).mpr (hposs hy)
    · rintro ⟨hle, hproj, _⟩ u hu
      have hu_up : u ∈ F.upClosure (F.poss a (F.proj hle x)) :=
        F.proj_preserve_ignorance a hle x
          (F.subset_upClosure (F.poss_subset_possSpace a w) hu)
      rcases (F.mem_upClosure_of_subset
        (F.poss_subset_possSpace a (F.proj hle x))).mp hu_up with ⟨hu_le, hmem⟩
      have hz_mem : (F.proj hu_le ⟨u, F.mem_spaceOf u⟩ : F.World) ∈ E := hproj hmem
      have hS_le : E.space ≤ F.possSpace a (F.proj hle x) := by
        simpa using E.space_le_spaceOf_of_mem hz_mem
      exact (E.proj_mem_iff hS_le hu_le ⟨u, F.mem_spaceOf u⟩).mp hz_mem

theorem know_def (a : Ag) (E : Event F) :
    (E.know a).carrier = { w : F.World | F.poss a w ⊆ E.carrier } ∧
      (E.know a).space = E.space := by exact ⟨rfl, rfl⟩

@[simp, grind =] theorem know_space (a : Ag) (E : Event F) :
    (E.know a).space = E.space := by rfl

@[simp, grind =] theorem mem_know_iff {a : Ag} {E : Event F} {w : F.World} :
    w ∈ E.know a ↔ ∀ w' ∈ F.poss a w, w' ∈ E := by rfl

/-- Syntax-free awareness operator
$A_a(E) := (\{w \mid \Pi_a(w) \subseteq S(E)^\uparrow\}, S(E))$. -/
def aware (a : Ag) (E : Event F) : Event F where
  carrier := { w : F.World | F.poss a w ⊆ F.upClosure (E.space : Set F.World) }
  space := E.space
  eq_upClosure :=
    ((Event.ofSub F E.space (E.space : Set F.World) Set.Subset.rfl).know a).eq_upClosure

theorem aware_def (a : Ag) (E : Event F) :
    (E.aware a).carrier = { w : F.World | F.poss a w ⊆ F.upClosure (E.space : Set F.World) } ∧
      (E.aware a).space = E.space := by exact ⟨rfl, rfl⟩

@[simp, grind =] theorem aware_space (a : Ag) (E : Event F) :
    (E.aware a).space = E.space := by rfl

@[simp, grind =] theorem mem_aware_iff {a : Ag} {E : Event F} {w : F.World} :
    w ∈ E.aware a ↔ F.poss a w ⊆ F.upClosure (E.space : Set F.World) := by rfl

/-- Agent $a$ is aware of event $E$ at $w$ iff $E.\mathrm{space} \le S(\Pi_a(w))$. -/
theorem mem_aware_iff_space_le {a : Ag} {E : Event F} {w : F.World} :
    w ∈ E.aware a ↔ E.space ≤ F.possSpace a w := by
  rw [mem_aware_iff]
  refine ⟨fun h ↦ ?_, fun hle u hu ↦ ?_⟩
  · obtain ⟨u, hu⟩ := F.poss_nonempty a w
    exact F.spaceOf_eq_iff.mpr (F.poss_subset_possSpace a w hu) ▸
      F.mem_upClosure_space_iff.mp (h hu)
  · exact F.mem_upClosure_space_iff.mpr
      ((F.spaceOf_eq_iff.mpr (F.poss_subset_possSpace a w hu)).symm ▸ hle)

/-- Modica–Rustichini event identity: $A_a(E) = K_a(E) \cup K_a(\neg K_a(E))$. -/
theorem mem_aware_iff_know_or {a : Ag} {E : Event F} {w : F.World} :
    w ∈ E.aware a ↔ w ∈ E.know a ∨ w ∈ (E.know a).neg.know a := by
  rw [mem_aware_iff_space_le]
  constructor
  · intro hle
    by_cases hk : w ∈ E.know a
    · exact Or.inl hk
    · refine Or.inr ?_
      rw [mem_know_iff]
      intro u hu
      rw [mem_neg_iff, know_space]
      exact ⟨(F.spaceOf_eq_iff.mpr (F.poss_subset_possSpace a w hu)).symm ▸ hle,
        fun huk ↦ hk fun v hv ↦ mem_know_iff.mp huk v (F.stationarity a hu ▸ hv)⟩
  · rintro (hk | hnk) <;> obtain ⟨u, hu⟩ := F.poss_nonempty a w <;>
      have hu_eq : F.spaceOf u = F.possSpace a w :=
        F.spaceOf_eq_iff.mpr (F.poss_subset_possSpace a w hu)
    · exact hu_eq ▸ E.space_le_spaceOf_of_mem (mem_know_iff.mp hk u hu)
    · exact hu_eq ▸ (mem_neg_iff.mp (mem_know_iff.mp hnk u hu)).1

end Event

/-! ### Unawareness Structures and Three-Valued Modal-Epistemic Semantics -/

/-- A Heifetz–Meier–Schipper *unawareness structure* extends an unawareness frame with an atomic
valuation assigning an upward-closed event to every propositional variable in `At`. -/
structure Structure (Ag : Type u) (At : Type v) : Type (max u v (w + 1))
    extends Frame.{u, w} Ag where
  /-- Event valuation $V : \mathrm{At} \to \mathrm{Event}(\mathsf{F})$ on propositional atoms. -/
  val : At → Event toFrame

namespace Structure

variable {Ag : Type u} {At : Type v}

/-- Propositional atoms having a determinate truth value throughout a set of worlds $O$. -/
def definedAtoms (M : Structure.{u, v, w} Ag At) (O : Set M.World) : Set At :=
  { p : At | O ⊆ (M.val p).carrier ∪ (M.val p).neg.carrier }

theorem definedAtoms_def (M : Structure.{u, v, w} Ag At) (O : Set M.World) :
    M.definedAtoms O = { p : At | O ⊆ (M.val p).carrier ∪ (M.val p).neg.carrier } := by rfl

/-- An atom $p$ is defined on state space $S$ iff $S(V(p)) \le S$. -/
@[simp, grind =] theorem mem_definedAtoms_space_iff {M : Structure.{u, v, w} Ag At}
    {S : M.Space} {p : At} : p ∈ M.definedAtoms (S : Set M.World) ↔ (M.val p).space ≤ S := by
  rw [definedAtoms_def, Set.mem_ofPred_eq, (M.val p).carrier_union_neg_carrier]
  refine ⟨fun h ↦ ?_, fun hle w hw ↦
    M.mem_upClosure_space_iff.mpr ((M.spaceOf_eq_iff.mpr hw).symm ▸ hle)⟩
  obtain ⟨w, hw⟩ := M.spaces_nonempty S
  exact M.spaceOf_eq_iff.mpr hw ▸ M.mem_upClosure_space_iff.mp (h hw)

/-- Defined-atom sets are monotone along the state-space lattice order. -/
theorem definedAtoms_mono_space {M : Structure.{u, v, w} Ag At} {S₁ S₂ : M.Space}
    (h : S₁ ≤ S₂) : M.definedAtoms (S₁ : Set M.World) ⊆ M.definedAtoms (S₂ : Set M.World) :=
  fun _ hp ↦ M.mem_definedAtoms_space_iff.mpr (le_trans (M.mem_definedAtoms_space_iff.mp hp) h)

/-- Defined atoms on a meet of two state spaces equal the intersection of their defined atoms. -/
@[simp, grind =] theorem definedAtoms_inf (M : Structure.{u, v, w} Ag At) (S₁ S₂ : M.Space) :
    M.definedAtoms ((S₁ ⊓ S₂ : M.Space) : Set M.World) =
      M.definedAtoms (S₁ : Set M.World) ∩ M.definedAtoms (S₂ : Set M.World) := by
  ext p; simp [le_inf_iff]

/-- Every propositional atom is defined on the richest state space $\top$. -/
@[simp, grind =] theorem definedAtoms_top (M : Structure.{u, v, w} Ag At) :
    M.definedAtoms ((⊤ : M.Space) : Set M.World) = Set.univ := by ext p; simp

/-- Minimal state space $S_X := \bigsqcup_{p \in X} S(V(p))$ in which every atom of $X$ is
defined. -/
def minSpace (M : Structure.{u, v, w} Ag At) (X : Set At) : M.Space :=
  ⨆ p ∈ X, (M.val p).space

theorem minSpace_def (M : Structure.{u, v, w} Ag At) (X : Set At) :
    M.minSpace X = ⨆ p ∈ X, (M.val p).space := by rfl

/-- Universal property of `M.minSpace X` as left adjoint to `M.definedAtoms` on `M.Space`. -/
theorem minSpace_le_iff {M : Structure.{u, v, w} Ag At} {X : Set At} {S : M.Space} :
    M.minSpace X ≤ S ↔ X ⊆ M.definedAtoms (S : Set M.World) := by
  simp [minSpace_def, Set.subset_def]

/-- Every atom in $X$ is defined on `M.minSpace X`. -/
theorem subset_definedAtoms_minSpace (M : Structure.{u, v, w} Ag At) (X : Set At) :
    X ⊆ M.definedAtoms (M.minSpace X : Set M.World) :=
  M.minSpace_le_iff.mp le_rfl

/-- Monotonicity of `M.minSpace` with respect to set inclusion. -/
theorem minSpace_mono {M : Structure.{u, v, w} Ag At} {X Y : Set At} (h : X ⊆ Y) :
    M.minSpace X ≤ M.minSpace Y :=
  M.minSpace_le_iff.mpr (h.trans (M.subset_definedAtoms_minSpace Y))

/-- When $X$ is the defined-atom vocabulary of some space, `M.minSpace X` has vocabulary $X$. -/
theorem definedAtoms_minSpace_of_exists {M : Structure.{u, v, w} Ag At} {X : Set At}
    (h : ∃ S : M.Space, M.definedAtoms (S : Set M.World) = X) :
    M.definedAtoms (M.minSpace X : Set M.World) = X := by
  rcases h with ⟨S, rfl⟩
  exact Set.Subset.antisymm
    (M.definedAtoms_mono_space (M.minSpace_le_iff.mpr Set.Subset.rfl))
    (M.subset_definedAtoms_minSpace _)

/-- Event $\llbracket \varphi \rrbracket_M$ assigned to a multimodal formula in `M`. -/
def evalEvent (M : Structure.{u, v, w} Ag At) : MultiModal.Formula Ag At → Event M.toFrame
  | .bot => Event.bot M.toFrame
  | .var p => M.val p
  | .neg φ => (M.evalEvent φ).neg
  | .and φ ψ => (M.evalEvent φ).inf (M.evalEvent ψ)
  | .box a φ => (M.evalEvent φ).know a

theorem evalEvent_def (M : Structure.{u, v, w} Ag At) (φ : MultiModal.Formula Ag At) :
    M.evalEvent φ = match φ with
      | .bot => Event.bot M.toFrame | .var p => M.val p
      | .neg ψ => (M.evalEvent ψ).neg | .and ψ χ => (M.evalEvent ψ).inf (M.evalEvent χ)
      | .box a ψ => (M.evalEvent ψ).know a := by cases φ <;> rfl

@[simp, grind =] theorem evalEvent_bot (M : Structure.{u, v, w} Ag At) :
    M.evalEvent .bot = Event.bot M.toFrame := by rfl

@[simp, grind =] theorem evalEvent_var (M : Structure.{u, v, w} Ag At) (p : At) :
    M.evalEvent (.var p) = M.val p := by rfl

@[simp, grind =] theorem evalEvent_neg (M : Structure.{u, v, w} Ag At)
    (φ : MultiModal.Formula Ag At) : M.evalEvent (.neg φ) = (M.evalEvent φ).neg := by rfl

@[simp, grind =] theorem evalEvent_and (M : Structure.{u, v, w} Ag At)
    (φ ψ : MultiModal.Formula Ag At) :
    M.evalEvent (.and φ ψ) = (M.evalEvent φ).inf (M.evalEvent ψ) := by rfl

@[simp, grind =] theorem evalEvent_box (M : Structure.{u, v, w} Ag At) (a : Ag)
    (φ : MultiModal.Formula Ag At) :
    M.evalEvent (.box a φ) = (M.evalEvent φ).know a := by rfl

/-- The base space of $\llbracket \varphi \rrbracket_M$ is the minimal space of `φ.atoms`. -/
@[simp, grind =] theorem evalEvent_space (M : Structure.{u, v, w} Ag At)
    (φ : MultiModal.Formula Ag At) : (M.evalEvent φ).space = M.minSpace φ.atoms := by
  induction φ with
  | bot | var _ => simp [minSpace_def]
  | neg _ ih | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, minSpace_def, iSup_or, iSup_sup_eq]

/-- Three-valued formula satisfaction $M, w \models \varphi$ via event membership. -/
def Satisfies (M : Structure.{u, v, w} Ag At) (w : M.World)
    (φ : MultiModal.Formula Ag At) : Prop := w ∈ M.evalEvent φ

theorem satisfies_def (M : Structure.{u, v, w} Ag At) (w : M.World)
    (φ : MultiModal.Formula Ag At) : M.Satisfies w φ = (w ∈ M.evalEvent φ) := by rfl

@[simp] theorem satisfies_bot (M : Structure.{u, v, w} Ag At) (w : M.World) :
    ¬ M.Satisfies w .bot := Event.not_mem_bot w

@[simp] theorem satisfies_top (M : Structure.{u, v, w} Ag At) (w : M.World) :
    M.Satisfies w .top := by
  rw [MultiModal.Formula.top_def, satisfies_def, evalEvent_neg, evalEvent_bot,
    Event.mem_neg_iff, Event.bot_space]
  exact ⟨bot_le, Event.not_mem_bot w⟩

@[simp, grind =] theorem satisfies_var (M : Structure.{u, v, w} Ag At) (w : M.World) (p : At) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := by rfl

/-- Negation $\neg \varphi$ holds at $w$ iff all atoms of $\varphi$ are defined in $S(w)$ and
$M, w \not\models \varphi$. -/
@[simp, grind =] theorem satisfies_neg (M : Structure.{u, v, w} Ag At) (w : M.World)
    (φ : MultiModal.Formula Ag At) :
    M.Satisfies w (.neg φ) ↔
      φ.atoms ⊆ M.definedAtoms (M.spaceOf w : Set M.World) ∧ ¬ M.Satisfies w φ := by
  rw [satisfies_def, satisfies_def, evalEvent_neg, Event.mem_neg_iff, evalEvent_space,
    M.minSpace_le_iff]

@[simp, grind =] theorem satisfies_and (M : Structure.{u, v, w} Ag At) (w : M.World)
    (φ ψ : MultiModal.Formula Ag At) :
    M.Satisfies w (.and φ ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by rfl

@[simp, grind =] theorem satisfies_box (M : Structure.{u, v, w} Ag At) (w : M.World) (a : Ag)
    (φ : MultiModal.Formula Ag At) :
    M.Satisfies w (.box a φ) ↔ ∀ w' ∈ M.poss a w, M.Satisfies w' φ := by rfl

/-- Satisfaction of $\varphi$ at $w$ entails that every atom of $\varphi$ is defined in $S(w)$. -/
theorem atoms_subset_of_satisfies {M : Structure.{u, v, w} Ag At} {w : M.World}
    {φ : MultiModal.Formula Ag At} (h : M.Satisfies w φ) :
    φ.atoms ⊆ M.definedAtoms (M.spaceOf w : Set M.World) :=
  M.minSpace_le_iff.mp (M.evalEvent_space φ ▸ Event.space_le_spaceOf_of_mem h)

@[simp, grind =] theorem satisfies_or (M : Structure.{u, v, w} Ag At) (w : M.World)
    (φ ψ : MultiModal.Formula Ag At) :
    M.Satisfies w (φ.or ψ) ↔
      φ.atoms ∪ ψ.atoms ⊆ M.definedAtoms (M.spaceOf w : Set M.World) ∧
        (M.Satisfies w φ ∨ M.Satisfies w ψ) := by
  rw [MultiModal.Formula.or_def, satisfies_neg, MultiModal.Formula.atoms_and,
    MultiModal.Formula.atoms_neg, MultiModal.Formula.atoms_neg, satisfies_and,
    satisfies_neg, satisfies_neg]
  refine ⟨fun ⟨hsub, hnot⟩ ↦ ⟨hsub, ?_⟩, ?_⟩
  · by_contra hnor; push Not at hnor
    exact hnot ⟨⟨Set.subset_union_left.trans hsub, hnor.1⟩,
      ⟨Set.subset_union_right.trans hsub, hnor.2⟩⟩
  · rintro ⟨hsub, hφ | hψ⟩ <;> refine ⟨hsub, fun h ↦ ?_⟩
    · exact h.1.2 hφ
    · exact h.2.2 hψ

/-- Modica–Rustichini awareness $A_a \varphi$ holds at $w$ iff all atoms of $\varphi$ are defined
in the agent's possibility space `M.possSpace a w`. -/
@[simp, grind =] theorem satisfies_aware (M : Structure.{u, v, w} Ag At) (w : M.World) (a : Ag)
    (φ : MultiModal.Formula Ag At) :
    M.Satisfies w (φ.aware a) ↔
      φ.atoms ⊆ M.definedAtoms (M.possSpace a w : Set M.World) := by
  rw [MultiModal.Formula.aware_def, satisfies_or]
  simp only [MultiModal.Formula.atoms_box, MultiModal.Formula.atoms_neg, Set.union_self]
  have haw : (M.Satisfies w (.box a φ) ∨ M.Satisfies w (.box a (.neg (.box a φ)))) ↔
      φ.atoms ⊆ M.definedAtoms (M.possSpace a w : Set M.World) := by
    change (w ∈ (M.evalEvent φ).know a ∨ w ∈ ((M.evalEvent φ).know a).neg.know a) ↔ _
    rw [← Event.mem_aware_iff_know_or, Event.mem_aware_iff_space_le, evalEvent_space,
      M.minSpace_le_iff]
  rw [haw]
  exact ⟨And.right, fun h ↦
    ⟨h.trans (M.definedAtoms_mono_space (M.possSpace_le_spaceOf a w)), h⟩⟩

@[simp, grind =] theorem satisfies_unaware (M : Structure.{u, v, w} Ag At) (w : M.World) (a : Ag)
    (φ : MultiModal.Formula Ag At) :
    M.Satisfies w (φ.unaware a) ↔
      φ.atoms ⊆ M.definedAtoms (M.spaceOf w : Set M.World) ∧
        ¬ φ.atoms ⊆ M.definedAtoms (M.possSpace a w : Set M.World) := by
  rw [MultiModal.Formula.unaware_def, satisfies_neg, MultiModal.Formula.atoms_aware,
    satisfies_aware]

/-- Projection invariance: when all atoms of $\varphi$ are defined in $S \le S'$, satisfaction of
$\varphi$ at $w \in S'$ agrees with satisfaction at its projection $r^S_{S'}(w) \in S$. -/
theorem satisfies_proj_iff {M : Structure.{u, v, w} Ag At} {S S' : M.Space} (h : S ≤ S')
    (w : S') {φ : MultiModal.Formula Ag At}
    (hφ : φ.atoms ⊆ M.definedAtoms (S : Set M.World)) :
    M.Satisfies (M.proj h w) φ ↔ M.Satisfies w φ :=
  Event.proj_mem_iff (M.evalEvent φ) (M.evalEvent_space φ ▸ M.minSpace_le_iff.mpr hφ) h w

/-- A formula $\varphi$ has a determinate truth value at $w$ if every atom occurring in $\varphi$
is either true or has true negation at $w$. -/
def DefinedAt (M : Structure.{u, v, w} Ag At) (w : M.World)
    (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ p ∈ φ.atoms, M.Satisfies w (.var p) ∨ M.Satisfies w (.neg (.var p))

theorem definedAt_def (M : Structure.{u, v, w} Ag At) (w : M.World)
    (φ : MultiModal.Formula Ag At) :
    M.DefinedAt w φ =
      ∀ p ∈ φ.atoms, M.Satisfies w (.var p) ∨ M.Satisfies w (.neg (.var p)) := by rfl

/-- $\varphi$ is defined at $w$ iff all of its atoms belong to `M.definedAtoms (M.spaceOf w)`. -/
theorem definedAt_iff_atoms_subset {M : Structure.{u, v, w} Ag At} {w : M.World}
    {φ : MultiModal.Formula Ag At} :
    M.DefinedAt w φ ↔ φ.atoms ⊆ M.definedAtoms (M.spaceOf w : Set M.World) := by
  rw [definedAt_def, Set.subset_def]
  refine forall₂_congr fun p _ ↦ ?_
  rw [satisfies_neg, MultiModal.Formula.atoms_var, Set.singleton_subset_iff]
  exact ⟨fun h ↦ h.elim (fun hp ↦ M.atoms_subset_of_satisfies hp rfl) And.left,
    fun hp ↦ (Classical.em (M.Satisfies w (.var p))).elim Or.inl fun hn ↦ Or.inr ⟨hp, hn⟩⟩

/-- $\varphi$ is defined at $w$ iff $M, w \models \varphi$ or $M, w \models \neg \varphi$. -/
theorem definedAt_iff_satisfies_or_neg {M : Structure.{u, v, w} Ag At} {w : M.World}
    {φ : MultiModal.Formula Ag At} :
    M.DefinedAt w φ ↔ M.Satisfies w φ ∨ M.Satisfies w (.neg φ) := by
  rw [definedAt_iff_atoms_subset, satisfies_neg]
  exact ⟨fun h ↦ (Classical.em (M.Satisfies w φ)).elim Or.inl fun hn ↦ Or.inr ⟨h, hn⟩,
    fun h ↦ h.elim M.atoms_subset_of_satisfies And.left⟩

/-- Weak three-valued validity of $\varphi$ in `M`: $\varphi$ holds at every world where it is
defined. -/
def ValidInStructure (M : Structure.{u, v, w} Ag At) (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ w : M.World, M.DefinedAt w φ → M.Satisfies w φ

theorem validInStructure_def (M : Structure.{u, v, w} Ag At) (φ : MultiModal.Formula Ag At) :
    M.ValidInStructure φ = ∀ w : M.World, M.DefinedAt w φ → M.Satisfies w φ := by rfl

@[simp, grind =] theorem validInStructure_iff {M : Structure.{u, v, w} Ag At}
    {φ : MultiModal.Formula Ag At} :
    M.ValidInStructure φ ↔ ∀ w : M.World, M.DefinedAt w φ → M.Satisfies w φ := by rfl

end Structure

/-- Validity of $\varphi$ across all unawareness structures in universe `w`. -/
def ValidOnAll {Ag : Type u} {At : Type v} (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ M : Structure.{u, v, w} Ag At, M.ValidInStructure φ

theorem validOnAll_def {Ag : Type u} {At : Type v} (φ : MultiModal.Formula Ag At) :
    ValidOnAll.{u, v, w} φ = ∀ M : Structure.{u, v, w} Ag At, M.ValidInStructure φ := by rfl

@[simp, grind =] theorem validOnAll_iff {Ag : Type u} {At : Type v}
    {φ : MultiModal.Formula Ag At} :
    ValidOnAll.{u, v, w} φ ↔ ∀ M : Structure.{u, v, w} Ag At, M.ValidInStructure φ := by rfl

/-! ### Concrete Two-Space Unawareness Structure Witness -/

section Witness

private inductive TwoSpaceWorld : Type
  | botWorld
  | topTrue
  | topFalse
  deriving DecidableEq

private def botSet : Set (ULift.{w} TwoSpaceWorld) := {ULift.up .botWorld}

private def topSet : Set (ULift.{w} TwoSpaceWorld) := {ULift.up .topTrue, ULift.up .topFalse}

private def twoSpaces : Set (Set (ULift.{w} TwoSpaceWorld)) := {botSet.{w}, topSet.{w}}

private def botElem : SpaceElem twoSpaces.{w} := ⟨botSet.{w}, Or.inl rfl⟩

private def topElem : SpaceElem twoSpaces.{w} := ⟨topSet.{w}, Or.inr rfl⟩

private def isTopSpace (S : SpaceElem twoSpaces.{w}) : Prop :=
  ULift.up .topTrue ∈ (S : Set (ULift.{w} TwoSpaceWorld))

private lemma not_isTopSpace_bot : ¬ isTopSpace botElem.{w} := by rintro ⟨⟩

private lemma isTopSpace_top : isTopSpace topElem.{w} := Or.inl rfl

private local instance instPartialOrderTwoSpaces : PartialOrder (SpaceElem twoSpaces.{w}) where
  le S₁ S₂ := isTopSpace S₁ → isTopSpace S₂
  lt S₁ S₂ := (isTopSpace S₁ → isTopSpace S₂) ∧ ¬ (isTopSpace S₂ → isTopSpace S₁)
  le_refl _ h := h
  le_trans _ _ _ h₁ h₂ hx := h₂ (h₁ hx)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by
    rintro ⟨_, rfl | rfl⟩ ⟨_, rfl | rfl⟩ h₁ h₂
    · rfl
    · exact False.elim (not_isTopSpace_bot (h₂ isTopSpace_top))
    · exact False.elim (not_isTopSpace_bot (h₁ isTopSpace_top))
    · rfl

private noncomputable local instance instSupSetTwoSpaces : SupSet (SpaceElem twoSpaces.{w}) where
  sSup 𝒜 := @ite _ (∃ S ∈ 𝒜, isTopSpace S) (Classical.propDecidable _) topElem.{w} botElem.{w}

private noncomputable local instance instCompleteLatticeTwoSpaces :
    CompleteLattice (SpaceElem twoSpaces.{w}) :=
  completeLatticeOfSup (SpaceElem twoSpaces.{w}) fun 𝒜 ↦ by
    classical
    refine ⟨fun S hS htop ↦ ?_, fun U hU hsup ↦ ?_⟩
    · change isTopSpace (if ∃ T ∈ 𝒜, isTopSpace T then topElem.{w} else botElem.{w})
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨S, hS, htop⟩)]
      exact isTopSpace_top
    · change isTopSpace (if ∃ T ∈ 𝒜, isTopSpace T then topElem.{w} else botElem.{w}) at hsup
      by_cases hex : ∃ T ∈ 𝒜, isTopSpace T
      · rcases hex with ⟨T, hT, hTtop⟩; exact hU hT hTtop
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)] at hsup
        exact False.elim (not_isTopSpace_bot hsup)

private lemma twoSpaces_bot_eq : (⊥ : SpaceElem twoSpaces.{w}) = botElem.{w} :=
  le_antisymm bot_le fun h ↦ False.elim (not_isTopSpace_bot h)

private lemma twoSpaces_top_eq : (⊤ : SpaceElem twoSpaces.{w}) = topElem.{w} :=
  le_antisymm (fun _ ↦ isTopSpace_top) le_top

private lemma eq_bot_of_lt {S S' : SpaceElem twoSpaces.{w}} (hle : S ≤ S') (hne : S ≠ S') :
    S = botElem.{w} := by
  rcases S with ⟨_, rfl | rfl⟩
  · rfl
  · rcases S' with ⟨_, rfl | rfl⟩
    · exact False.elim (not_isTopSpace_bot (hle isTopSpace_top))
    · exact False.elim (hne rfl)

private noncomputable def twoProj {S S' : SpaceElem twoSpaces.{w}} (h : S ≤ S') (x : S') : S :=
  @dite S (S = S') (Classical.propDecidable _)
    (fun hEq ↦ ⟨x.val, (congrArg SpaceElem.val hEq).symm ▸ x.property⟩)
    (fun hne ↦ ⟨ULift.up .botWorld, (congrArg SpaceElem.val (eq_bot_of_lt h hne)).symm ▸ rfl⟩)

private lemma twoProj_refl (S : SpaceElem twoSpaces.{w}) : twoProj (le_refl S) = id := by
  funext ⟨x, hx⟩
  apply Subtype.ext
  change (@dite S (S = S) (Classical.propDecidable _) _ _).val = x
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

private lemma twoProj_surjective {S S' : SpaceElem twoSpaces.{w}} (h : S ≤ S') :
    Function.Surjective (twoProj h) := by
  by_cases hEq : S = S'
  · subst hEq; rw [twoProj_refl]; exact Function.surjective_id
  · have hS : S = botElem.{w} := eq_bot_of_lt h hEq
    have hS' : S' = topElem.{w} := by
      rcases S' with ⟨_, rfl | rfl⟩
      · exact False.elim (hEq hS)
      · rfl
    subst hS hS'
    rintro ⟨⟨w⟩, hw⟩; cases hw
    refine ⟨⟨ULift.up .topTrue, Or.inl rfl⟩, Subtype.ext ?_⟩
    change (@dite botElem.{w} (botElem.{w} = topElem.{w}) (Classical.propDecidable _) _ _).val = _
    rw [dite_eq_right_of_eq_false (eq_false hEq)]

private noncomputable abbrev twoFrame (Ag : Type u) : Frame.{u, w} Ag where
  World := ULift.{w} TwoSpaceWorld
  spaces := twoSpaces.{w}
  spaces_nonempty := by
    rintro ⟨_, rfl | rfl⟩
    · exact ⟨ULift.up .botWorld, rfl⟩
    · exact ⟨ULift.up .topTrue, Or.inl rfl⟩
  spaces_pairwiseDisjoint := by
    rintro _ (rfl | rfl) _ (rfl | rfl) hne
    · exact False.elim (hne rfl)
    · rw [Function.onFun, Set.disjoint_left]; rintro _ rfl (h | h) <;> cases h
    · rw [Function.onFun, Set.disjoint_left]; rintro _ (h | h) rfl <;> cases h
    · exact False.elim (hne rfl)
  sUnion_spaces := by
    ext ⟨w⟩; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    cases w
    · exact ⟨botSet.{w}, Or.inl rfl, rfl⟩
    · exact ⟨topSet.{w}, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨topSet.{w}, Or.inr rfl, Or.inr rfl⟩
  card_le_of_le {_ _} h := Cardinal.mk_le_of_surjective (twoProj_surjective h)
  proj h := twoProj h
  proj_surjective h := twoProj_surjective h
  proj_refl := twoProj_refl
  proj_comp {S S' S''} h₁ h₂ := by
    by_cases h₁₂ : S = S'
    · subst h₁₂; simp [twoProj_refl]
    · by_cases h₂₃ : S' = S''
      · subst h₂₃; simp [twoProj_refl]
      · have hS' : S' = botElem.{w} := eq_bot_of_lt h₂ h₂₃
        have hle_bot : S ≤ botElem.{w} := hS' ▸ h₁
        exact False.elim (h₁₂ (hS'.symm ▸ le_antisymm hle_bot (twoSpaces_bot_eq ▸ bot_le)))
  poss _ _ := botSet.{w}
  confinement _ {_ _} _ := ⟨botElem.{w}, twoSpaces_bot_eq ▸ bot_le, Set.Subset.rfl⟩
  gen_refl _ := by
    rintro ⟨w⟩; rw [mem_spaceUpClosure_iff]
    cases w
    · exact ⟨botElem.{w}, botElem.{w}, le_rfl, rfl, Set.Subset.rfl,
        (twoProj (le_refl botElem.{w}) ⟨ULift.up .botWorld, rfl⟩).property⟩
    · exact ⟨botElem.{w}, topElem.{w}, twoSpaces_bot_eq ▸ bot_le, Or.inl rfl, Set.Subset.rfl,
        (twoProj (twoSpaces_bot_eq ▸ bot_le) ⟨ULift.up .topTrue, Or.inl rfl⟩).property⟩
    · exact ⟨botElem.{w}, topElem.{w}, twoSpaces_bot_eq ▸ bot_le, Or.inr rfl, Set.Subset.rfl,
        (twoProj (twoSpaces_bot_eq ▸ bot_le) ⟨ULift.up .topFalse, Or.inr rfl⟩).property⟩
  stationarity _ {_ _} _ := rfl
  proj_preserve_ignorance _ {_ _} _ _ := Set.Subset.rfl
  proj_preserve_knowledge _ {S S' _} h₁ _ _ hsub := by
    have hS' : S' = botElem.{w} := by
      rcases S' with ⟨_, rfl | rfl⟩
      · rfl
      · rcases hsub rfl with h | h <;> cases h
    have hS : S = botElem.{w} := le_antisymm (hS' ▸ h₁) (twoSpaces_bot_eq ▸ bot_le)
    subst hS hS'; ext u
    rw [twoProj_refl, Set.image_id]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, _, hv, hEq⟩ ↦ hEq ▸ hv, fun hu ↦ ⟨u, hu, hu, rfl⟩⟩

private lemma topSub :
    ({ULift.up .topTrue} : Set (ULift.{w} TwoSpaceWorld)) ⊆ (topElem.{w} : Set _) :=
  fun _ hx ↦ Or.inl (Set.mem_singleton_iff.mp hx)

private noncomputable abbrev twoStructure (Ag : Type u) (At : Type v) :
    Structure.{u, v, w} Ag At where
  toFrame := twoFrame.{u, w} Ag
  val _ := Event.ofSub (twoFrame.{u, w} Ag) topElem.{w} {ULift.up .topTrue} topSub.{w}

/-- Non-vacuity witness: for any agent `a : Ag` and propositional variable `p : At`, there exists
a two-space unawareness structure `M : Structure.{u, v, w} Ag At` with `⊥ ≠ ⊤` whose top space
contains two distinct states `w₁ ≠ w₂` satisfying `p` and `¬p` respectively while agent `a` is
unaware of `p` at `w₁`, and whose bottom space contains a state `w₀` at which neither `p` nor
`¬p` holds. -/
theorem exists_twoSpace_unaware_structure {Ag : Type u} {At : Type v} (a : Ag) (p : At) :
    ∃ (M : Structure.{u, v, w} Ag At) (w₀ w₁ w₂ : M.World),
      (⊥ : M.Space) ≠ ⊤ ∧
      w₀ ∈ ((⊥ : M.Space) : Set M.World) ∧
      w₁ ∈ ((⊤ : M.Space) : Set M.World) ∧
      w₂ ∈ ((⊤ : M.Space) : Set M.World) ∧
      w₁ ≠ w₂ ∧
      M.Satisfies w₁ (.var p) ∧
      M.Satisfies w₂ (.neg (.var p)) ∧
      M.Satisfies w₁ ((MultiModal.Formula.var p).unaware a) ∧
      ¬ M.Satisfies w₀ (.var p) ∧
      ¬ M.Satisfies w₀ (.neg (.var p)) ∧
      ¬ M.DefinedAt w₀ (.var p) := by
  let M : Structure.{u, v, w} Ag At := twoStructure.{u, v, w} Ag At
  let w₀ : M.World := ULift.up .botWorld
  let w₁ : M.World := ULift.up .topTrue
  let w₂ : M.World := ULift.up .topFalse
  have hsp₀ : M.spaceOf w₀ = botElem.{w} := M.spaceOf_eq_iff.mpr rfl
  have hsp₁ : M.spaceOf w₁ = topElem.{w} := M.spaceOf_eq_iff.mpr (Or.inl rfl)
  have hsp₂ : M.spaceOf w₂ = topElem.{w} := M.spaceOf_eq_iff.mpr (Or.inr rfl)
  have hbot_eq : (⊥ : M.Space) = botElem.{w} := twoSpaces_bot_eq
  have htop_eq : (⊤ : M.Space) = topElem.{w} := twoSpaces_top_eq
  refine ⟨M, w₀, w₁, w₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hEq : botElem.{w} = topElem.{w} := hbot_eq.symm.trans (h.trans htop_eq)
    exact not_isTopSpace_bot (hEq ▸ isTopSpace_top)
  · rw [hbot_eq]; rfl
  · rw [htop_eq]; exact Or.inl rfl
  · rw [htop_eq]; exact Or.inr rfl
  · intro h; cases ULift.up.inj h
  · rw [Structure.satisfies_var]
    exact (M.subset_upClosure topSub.{w}) rfl
  · rw [Structure.satisfies_neg, hsp₂, MultiModal.Formula.atoms_var, Set.singleton_subset_iff,
      M.mem_definedAtoms_space_iff]
    refine ⟨le_rfl, fun hsat ↦ ?_⟩
    have hup : w₂ ∈ M.upClosure {w₁} :=
      (Event.mem_ofSub_iff (hD := topSub.{w})).mp ((M.satisfies_var w₂ p).mp hsat)
    have hmem : w₂ ∈ ({w₁} : Set M.World) := by
      rw [← M.upClosure_inter_space topSub.{w}]
      exact ⟨hup, Or.inr rfl⟩
    cases ULift.up.inj hmem
  · have hposs : M.possSpace a w₁ = botElem.{w} := M.possSpace_eq_iff.mpr Set.Subset.rfl
    rw [Structure.satisfies_unaware, hsp₁, hposs, MultiModal.Formula.atoms_var,
      Set.singleton_subset_iff, Set.singleton_subset_iff, M.mem_definedAtoms_space_iff,
      M.mem_definedAtoms_space_iff]
    exact ⟨le_rfl, fun hle ↦ not_isTopSpace_bot (hle isTopSpace_top)⟩
  · intro hsat
    have hdef := M.atoms_subset_of_satisfies hsat rfl
    rw [hsp₀, M.mem_definedAtoms_space_iff] at hdef
    exact not_isTopSpace_bot (hdef isTopSpace_top)
  · intro hneg
    have hdef := ((M.satisfies_neg w₀ (.var p)).mp hneg).1 rfl
    rw [hsp₀, M.mem_definedAtoms_space_iff] at hdef
    exact not_isTopSpace_bot (hdef isTopSpace_top)
  · rw [Structure.definedAt_iff_atoms_subset]
    intro hsub
    have hdef := hsub rfl
    rw [hsp₀, M.mem_definedAtoms_space_iff] at hdef
    exact not_isTopSpace_bot (hdef isTopSpace_top)

end Witness

end Unawareness
