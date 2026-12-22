module

public import TauCeti.Topology.Sets.Clopens
public import PaperLib.Logic.NonClassical.ModalAlgebra
public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Sets.Closeds

import PaperLib.Logic.NonClassical.EsakiaDuality

/-!
# Boolean Ultrafilters, Stone Spaces, and Stone's Representation and Duality

This module develops Boolean ultrafilters and their equivalences with prime order filters,
maximal proper order filters, and two-valued bounded lattice homomorphisms; constructs the Stone
spectrum `StoneSpectrum B` of a Boolean algebra `B` as a compact Hausdorff zero-dimensional totally
disconnected space; proves Stone's algebraic representation theorem
`B ≃o TopologicalSpace.Clopens (StoneSpectrum B)` and set-algebra embedding; establishes
contravariant functoriality and unconditional injective–surjective morphism duality between Boolean
algebras and Stone spaces; proves spatial Stone duality
`X ≃ₜ StoneSpectrum (TopologicalSpace.Clopens X)` for compact Hausdorff totally disconnected spaces;
and provides concrete nontrivial positive and separation witnesses.

## Main declarations

- `Order.PFilter.IsUltrafilter`, `Order.PFilter.isUltrafilter_iff`,
  `Order.PFilter.isUltrafilter_iff_isPrime`, `Order.PFilter.eq_of_le_of_isPrime`,
  `Order.PFilter.isUltrafilter_iff_maximal_proper`: Boolean ultrafilters and their prime and
  maximal-proper characterizations.
- `BooleanAlgebra.primePFilterEquivBoolHom`: explicit bijection between prime order filters on `B`
  and bounded lattice homomorphisms `B → Bool`.
- `StoneSpectrum`, `StoneSpectrum.basicSet`, `StoneSpectrum.basicClopen`,
  `StoneSpectrum.instTopologicalSpace`, `StoneSpectrum.instCompactSpace`,
  `StoneSpectrum.instT2Space`, `StoneSpectrum.instZeroDimensionalSpace`,
  `StoneSpectrum.nonempty_iff_nontrivial`: the Stone spectrum and its Stone space topological
  structure.
- `StoneSpectrum.clopensOrderIso`, `StoneSpectrum.setEmbedding`,
  `StoneSpectrum.setEmbedding_injective`: Stone's algebraic clopen representation and power-set
  embedding.
- `TopologicalSpace.Clopens.comapHom`, `StoneSpectrum.comap`,
  `StoneSpectrum.surjective_comap_iff_injective`, `StoneSpectrum.injective_comap_iff_surjective`:
  contravariant clopen and spectral pullbacks and unconditional injective–surjective morphism
  duality.
- `StoneSpectrum.evalPoint`, `StoneSpectrum.evalContinuousMap`, `StoneSpectrum.evalHomeomorph`,
  `StoneSpectrum.exists_nontrivial_compact_not_totallyDisconnected_not_injective_evalPoint`:
  spatial Stone duality and nontrivial separation witnesses.

## References

* Rafał Gruszczyński, *Mathematical methods in region-based theories of space: the case of
  Whitehead points*, arXiv:2103.14446 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Boolean ultrafilters and two-valued homomorphisms -/

section Ultrafilters

namespace Order.PFilter

variable {B : Type*} [BooleanAlgebra B]

/-- An order filter `F` on a Boolean algebra `B` is an ultrafilter if `F` is proper (`⊥ ∉ F`) and
for every `a : B`, either `a ∈ F` or `aᶜ ∈ F`. -/
class IsUltrafilter (F : Order.PFilter B) : Prop where
  /-- A Boolean ultrafilter is a proper filter. -/
  isProper : F.IsProper
  /-- Every element or its Boolean complement belongs to the ultrafilter. -/
  mem_or_compl : ∀ a : B, a ∈ F ∨ aᶜ ∈ F

/-- Definitional characterization of `Order.PFilter.IsUltrafilter`. -/
theorem isUltrafilter_iff {F : Order.PFilter B} :
    F.IsUltrafilter ↔ F.IsProper ∧ ∀ a : B, a ∈ F ∨ aᶜ ∈ F :=
  ⟨fun h ↦ ⟨h.isProper, h.mem_or_compl⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every Boolean ultrafilter is a prime order filter. -/
theorem IsUltrafilter.isPrime {F : Order.PFilter B} (h : F.IsUltrafilter) : F.IsPrime := by
  rw [isPrime_iff]
  refine ⟨fun x y hxy hy hx ↦ hy (F.mem_of_le hxy hx),
    ⟨⊥, isProper_iff_bot_notMem.mp h.isProper⟩, fun x hx y hy ↦ ?_⟩
  refine ⟨x ⊔ y, fun hxy ↦ ?_, le_sup_left, le_sup_right⟩
  have hxc : xᶜ ∈ F := (h.mem_or_compl x).resolve_left hx
  exact hy (F.mem_of_le (by simp [inf_sup_right]) (F.inf_mem hxy hxc))

/-- Every prime order filter on a Boolean algebra is an ultrafilter. -/
theorem IsPrime.isUltrafilter {F : Order.PFilter B} (h : F.IsPrime) : F.IsUltrafilter :=
  ⟨h.isProper, fun a ↦ @mem_or_compl_mem B _ F h a⟩

/-- On a Boolean algebra, an order filter is an ultrafilter if and only if it is prime. -/
@[simp, grind =] theorem isUltrafilter_iff_isPrime {F : Order.PFilter B} :
    F.IsUltrafilter ↔ F.IsPrime :=
  ⟨IsUltrafilter.isPrime, IsPrime.isUltrafilter⟩

/-- Maximality of prime filters on a Boolean algebra: if `P` is prime, `Q` is proper, and
`P ≤ Q`, then `P = Q`. -/
theorem eq_of_le_of_isPrime {P Q : Order.PFilter B} (hP : P.IsPrime) (hQ : Q.IsProper)
    (hle : P ≤ Q) : P = Q := by
  ext a
  refine ⟨fun ha ↦ hle ha, fun haQ ↦ ?_⟩
  by_contra haP
  have hacP : aᶜ ∈ P := (@compl_mem_iff_notMem B _ P hP a).mpr haP
  have hbot : a ⊓ aᶜ ∈ Q := Q.inf_mem haQ (hle hacP)
  rw [inf_compl_eq_bot] at hbot
  exact isProper_iff_bot_notMem.mp hQ hbot

/-- Maximal-proper characterization of Boolean ultrafilters: an order filter `F` on a Boolean
algebra `B` is an ultrafilter if and only if `F` is proper and every proper filter `G ≥ F`
satisfies `F = G`. -/
theorem isUltrafilter_iff_maximal_proper {F : Order.PFilter B} :
    F.IsUltrafilter ↔ F.IsProper ∧ ∀ G : Order.PFilter B, G.IsProper → F ≤ G → F = G := by
  refine ⟨fun h ↦ ⟨h.isProper, fun G hG hle ↦
    eq_of_le_of_isPrime h.isPrime hG hle⟩, fun ⟨hF, hmax⟩ ↦ ?_⟩
  refine ⟨hF, fun a ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hac⟩ := hcon
  let G : Order.PFilter B := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {z : B | ∃ p ∈ F, p ⊓ a ≤ z}) ⟨a, ⊤, F.top_mem, by simp⟩
      (fun x ⟨p₁, hp₁, hx⟩ y ⟨p₂, hp₂, hy⟩ ↦
        ⟨x ⊓ y, ⟨p₁ ⊓ p₂, F.inf_mem hp₁ hp₂,
          (by ac_rfl : (p₁ ⊓ p₂) ⊓ a = (p₁ ⊓ a) ⊓ (p₂ ⊓ a)).trans_le (inf_le_inf hx hy)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)
  have hGprop : G.IsProper := by
    rw [isProper_iff_bot_notMem]
    rintro ⟨p, hp, hpbot⟩
    have hpac : p ≤ aᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (le_bot_iff.mp hpbot))
    exact hac (F.mem_of_le hpac hp)
  have haG : a ∈ G := ⟨⊤, F.top_mem, by simp⟩
  rw [← hmax G hGprop fun p hp ↦ ⟨p, hp, inf_le_left⟩] at haG
  exact ha haG

end Order.PFilter

namespace BooleanAlgebra

section BoolHom

variable {B : Type*} [BooleanAlgebra B]

variable (B) in
/-- Explicit bijection between prime order filters on a Boolean algebra `B` and two-valued bounded
lattice homomorphisms `BoundedLatticeHom B Bool`, sending `F` to `fun a ↦ decide (a ∈ F.1)` and
`φ` to `{a | φ a = true}`. -/
noncomputable def primePFilterEquivBoolHom :
    {F : Order.PFilter B // F.IsPrime} ≃ BoundedLatticeHom B Bool where
  toFun F :=
    { toFun := fun a ↦ @decide (a ∈ F.val) (Classical.propDecidable (a ∈ F.val))
      map_sup' := fun a b ↦ by
        have : F.val.IsPrime := F.property
        classical simp [Order.PFilter.sup_mem_iff]
      map_inf' := fun a b ↦ by classical simp
      map_top' := by classical simp
      map_bot' := by
        have : F.val.IsPrime := F.property
        classical simp }
  invFun φ :=
    ⟨Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {a : B | φ a = true}) ⟨⊤, map_top φ⟩
          (fun a ha b hb ↦ ⟨a ⊓ b, show φ (a ⊓ b) = true by
            rw [map_inf, show φ a = true from ha, show φ b = true from hb]; rfl,
            inf_le_left, inf_le_right⟩)
          (fun {a b} hab (ha : φ a = true) ↦ show φ b = true from
            eq_top_iff.mpr (by simpa [ha] using OrderHomClass.mono φ hab)),
      by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun a b hba hb (ha : φ b = true) ↦ hb (show φ a = true from
          eq_top_iff.mpr (by simpa [ha] using OrderHomClass.mono φ hba)),
          ⟨⊥, fun h : φ ⊥ = true ↦ Bool.false_ne_true ((map_bot φ).symm.trans h)⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab : φ (a ⊔ b) = true ↦ ?_, le_sup_left, le_sup_right⟩⟩
        rw [map_sup] at hab
        rcases max_choice (φ a) (φ b) with hmax | hmax
        · exact ha (show φ a = true from hmax.symm.trans hab)
        · exact hb (show φ b = true from hmax.symm.trans hab)⟩
  left_inv F := Subtype.ext <| SetLike.ext fun a ↦ by
    classical change decide (a ∈ F.val) = true ↔ a ∈ F.val; simp
  right_inv φ := BoundedLatticeHom.ext fun a ↦ Bool.eq_iff_iff.mpr <| by
    change @decide (φ a = true) (Classical.propDecidable _) = true ↔ φ a = true
    exact @decide_eq_true_iff (φ a = true) (Classical.propDecidable _)

/-- Forward evaluation of `BooleanAlgebra.primePFilterEquivBoolHom`. -/
@[simp, grind =] lemma primePFilterEquivBoolHom_apply
    (F : {F : Order.PFilter B // F.IsPrime}) (a : B) :
    primePFilterEquivBoolHom B F a =
      @decide (a ∈ F.val) (Classical.propDecidable (a ∈ F.val)) := rfl

/-- Membership characterization for `(BooleanAlgebra.primePFilterEquivBoolHom B).symm`. -/
@[simp, grind =] lemma mem_primePFilterEquivBoolHom_symm_apply
    (φ : BoundedLatticeHom B Bool) (a : B) :
    a ∈ ((primePFilterEquivBoolHom B).symm φ).val ↔ φ a = true := Iff.rfl

end BoolHom

end BooleanAlgebra

end Ultrafilters

/-! ### Stone spectrum and Stone space topology -/

/-- The Stone spectrum $\mathrm{Spec}_{\mathrm{B}}(B)$ of a Boolean algebra `B`, whose points are
prime order filters (ultrafilters) on `B`. -/
@[ext]
structure StoneSpectrum (B : Type*) [BooleanAlgebra B] where
  /-- The underlying order filter on `B`. -/
  toPFilter : Order.PFilter B
  /-- Primality of `toPFilter`. -/
  isPrime : toPFilter.IsPrime

namespace StoneSpectrum

section SpectrumTopology

variable {B : Type*} [BooleanAlgebra B]

/-- Automatic `Order.PFilter.IsPrime` instance for `U.toPFilter`. -/
instance instIsPrimeToPFilter (U : StoneSpectrum B) : U.toPFilter.IsPrime := U.isPrime

/-- Automatic `Order.PFilter.IsUltrafilter` instance for `U.toPFilter`. -/
instance instIsUltrafilterToPFilter (U : StoneSpectrum B) : U.toPFilter.IsUltrafilter :=
  U.isPrime.isUltrafilter

/-- `SetLike` membership of Boolean algebra elements in points of `StoneSpectrum B`. -/
instance instSetLike : SetLike (StoneSpectrum B) B where
  coe U := U.toPFilter
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by
      congr
      exact SetLike.coe_injective h

variable (B) in
/-- Equivalence between `StoneSpectrum B` and `{F : Order.PFilter B // F.IsPrime}`. -/
def equivSubtype :
    StoneSpectrum B ≃ {F : Order.PFilter B // F.IsPrime} where
  toFun U := ⟨U.toPFilter, U.isPrime⟩
  invFun F := ⟨F.val, F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equivSubtype_apply (U : StoneSpectrum B) :
    equivSubtype B U = ⟨U.toPFilter, U.isPrime⟩ := rfl

@[simp, grind =] lemma equivSubtype_symm_apply (F : {F : Order.PFilter B // F.IsPrime}) :
    (equivSubtype B).symm F = ⟨F.val, F.property⟩ := rfl

@[simp, grind =] lemma mem_mk {F : Order.PFilter B} {hF : F.IsPrime} {a : B} :
    a ∈ (⟨F, hF⟩ : StoneSpectrum B) ↔ a ∈ F := Iff.rfl

@[simp, grind =] lemma mem_toPFilter {U : StoneSpectrum B} {a : B} :
    a ∈ U.toPFilter ↔ a ∈ U := Iff.rfl

/-- Upward closure of membership in a point of `StoneSpectrum B`. -/
lemma mem_of_le {U : StoneSpectrum B} {a b : B} (hab : a ≤ b) (ha : a ∈ U) : b ∈ U :=
  U.toPFilter.mem_of_le hab ha

@[simp] lemma bot_notMem (U : StoneSpectrum B) : (⊥ : B) ∉ U := U.toPFilter.bot_notMem

@[simp] lemma top_mem (U : StoneSpectrum B) : (⊤ : B) ∈ U := U.toPFilter.top_mem

@[simp, grind =] lemma inf_mem_iff {U : StoneSpectrum B} {a b : B} : a ⊓ b ∈ U ↔ a ∈ U ∧ b ∈ U :=
  U.toPFilter.inf_mem_iff

@[simp, grind =] lemma sup_mem_iff {U : StoneSpectrum B} {a b : B} : a ⊔ b ∈ U ↔ a ∈ U ∨ b ∈ U :=
  Order.PFilter.sup_mem_iff

@[simp, grind =] lemma compl_mem_iff {U : StoneSpectrum B} {a : B} : aᶜ ∈ U ↔ a ∉ U :=
  Order.PFilter.compl_mem_iff_notMem

@[simp, grind =]
lemma sdiff_mem_iff {U : StoneSpectrum B} {a b : B} : a \ b ∈ U ↔ a ∈ U ∧ b ∉ U := by
  rw [sdiff_eq, inf_mem_iff, compl_mem_iff]

@[simp, grind =] lemma himp_mem_iff {U : StoneSpectrum B} {a b : B} : a ⇨ b ∈ U ↔ (a ∈ U → b ∈ U) :=
  Order.PFilter.himp_mem_iff

/-- Every ultrafilter in `StoneSpectrum B` contains either `a` or `aᶜ`. -/
theorem mem_or_compl_mem (U : StoneSpectrum B) (a : B) : a ∈ U ∨ aᶜ ∈ U :=
  Order.PFilter.mem_or_compl_mem U.toPFilter a

@[simp, grind =]
lemma finsetSup_mem_iff {ι : Type*} {s : Finset ι} {f : ι → B} {U : StoneSpectrum B} :
    s.sup f ∈ U ↔ ∃ i ∈ s, f i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [ih]

/-- Basic Stone subset $\widehat{a} = \{U \in \mathrm{Spec}_{\mathrm{B}}(B) \mid a \in U\}$. -/
def basicSet (a : B) : Set (StoneSpectrum B) := {U | a ∈ U}

/-- Definitional unfolding of `StoneSpectrum.basicSet`. -/
lemma basicSet_def (a : B) : basicSet a = {U : StoneSpectrum B | a ∈ U} := rfl

@[simp, grind =]
lemma mem_basicSet {a : B} {U : StoneSpectrum B} : U ∈ basicSet a ↔ a ∈ U := Iff.rfl

/-- The basic Stone set of `⊥` is empty. -/
@[simp, grind =] theorem basicSet_bot : basicSet (⊥ : B) = ∅ := by ext U; simp

/-- The basic Stone set of `⊤` is the whole spectrum. -/
@[simp, grind =] theorem basicSet_top : basicSet (⊤ : B) = Set.univ := by ext U; simp

/-- Basic Stone sets convert binary meets to intersections. -/
@[simp, grind =]
theorem basicSet_inf (a b : B) : basicSet (a ⊓ b) = basicSet a ∩ basicSet b := by ext U; simp

/-- Basic Stone sets convert binary joins to unions. -/
@[simp, grind =]
theorem basicSet_sup (a b : B) : basicSet (a ⊔ b) = basicSet a ∪ basicSet b := by ext U; simp

/-- Basic Stone sets convert Boolean complements to set complements. -/
@[simp, grind =] theorem basicSet_compl (a : B) : basicSet aᶜ = (basicSet a)ᶜ := by ext U; simp

/-- Basic Stone sets convert relative differences to set differences. -/
@[simp, grind =]
theorem basicSet_sdiff (a b : B) : basicSet (a \ b) = basicSet a \ basicSet b := by ext U; simp

@[simp, grind =] lemma basicSet_finsetSup {ι : Type*} (s : Finset ι) (f : ι → B) :
    basicSet (s.sup f) = ⋃ i ∈ s, basicSet (f i) := by ext U; simp

/-- The Stone topology on `StoneSpectrum B`, generated by the basic sets `basicSet a`. -/
instance instTopologicalSpace : TopologicalSpace (StoneSpectrum B) :=
  TopologicalSpace.generateFrom (Set.range (basicSet (B := B)))

/-- The family `Set.range basicSet` forms a topological basis for `StoneSpectrum B`. -/
theorem isTopologicalBasis_range_basicSet :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicSet (B := B))) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ U hU
    exact ⟨basicSet (a ⊓ b), ⟨a ⊓ b, rfl⟩, by simpa using hU, by simp⟩
  sUnion_eq := Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨Set.univ, ⟨⊤, basicSet_top⟩, trivial⟩
  eq_generateFrom := rfl

/-- Every basic set `basicSet a` is open in `StoneSpectrum B`. -/
theorem isOpen_basicSet (a : B) : IsOpen (basicSet a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- Every basic set `basicSet a` is closed in `StoneSpectrum B`. -/
theorem isClosed_basicSet (a : B) : IsClosed (basicSet a) := by
  rw [← isOpen_compl_iff, ← basicSet_compl]
  exact isOpen_basicSet aᶜ

/-- Every basic set `basicSet a` is clopen in `StoneSpectrum B`. -/
theorem isClopen_basicSet (a : B) : IsClopen (basicSet a) :=
  ⟨isClosed_basicSet a, isOpen_basicSet a⟩

/-- Bundled basic clopen set $\widehat{a} \in \mathrm{Clopen}(\mathrm{Spec}_{\mathrm{B}}(B))$. -/
def basicClopen (a : B) : TopologicalSpace.Clopens (StoneSpectrum B) :=
  ⟨basicSet a, isClopen_basicSet a⟩

/-- Definitional unfolding of `StoneSpectrum.basicClopen`. -/
lemma basicClopen_def (a : B) : basicClopen a = ⟨basicSet a, isClopen_basicSet a⟩ := rfl

@[simp, grind =]
lemma coe_basicClopen (a : B) : (basicClopen a : Set (StoneSpectrum B)) = basicSet a := rfl

@[simp, grind =]
lemma mem_basicClopen {a : B} {U : StoneSpectrum B} : U ∈ basicClopen a ↔ a ∈ U := Iff.rfl

/-- Characteristic indicator map embedding `StoneSpectrum B` into the Cantor cube `B → Bool`. -/
noncomputable def indicator (U : StoneSpectrum B) (a : B) : Bool := by
  classical exact decide (a ∈ U)

/-- Definitional unfolding of `StoneSpectrum.indicator`. -/
lemma indicator_def (U : StoneSpectrum B) (a : B) :
    U.indicator a = @decide (a ∈ U) (Classical.propDecidable (a ∈ U)) := by classical rfl

@[simp, grind =] lemma indicator_eq_true_iff {U : StoneSpectrum B} {a : B} :
    U.indicator a = true ↔ a ∈ U := by classical simp [indicator]

@[simp, grind =] lemma indicator_eq_false_iff {U : StoneSpectrum B} {a : B} :
    U.indicator a = false ↔ a ∉ U := by classical simp [indicator]

/-- `StoneSpectrum.indicator` is injective. -/
theorem indicator_injective : Function.Injective (indicator (B := B)) := fun _ _ h ↦
  SetLike.ext fun a ↦ by rw [← indicator_eq_true_iff, ← indicator_eq_true_iff, h]

/-- The Stone topology on `StoneSpectrum B` coincides with the subspace topology induced from
`B → Bool` along `indicator`. -/
theorem eq_induced_indicator :
    (instTopologicalSpace : TopologicalSpace (StoneSpectrum B)) =
      TopologicalSpace.induced indicator Pi.topologicalSpace := by
  refine le_antisymm ?_ ?_
  · refine continuous_iff_le_induced.mp (continuous_pi fun a ↦ (continuous_bool_rng true).mpr ?_)
    convert isClopen_basicSet a using 1
    ext U; simp
  · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro _ ⟨a, rfl⟩
    refine isOpen_induced_iff.mpr ⟨(fun g : B → Bool ↦ g a) ⁻¹' {true},
      (isOpen_discrete {true}).preimage (continuous_apply a), ?_⟩
    ext U; simp

private def indicatorConstraintSet : Set (B → Bool) :=
  {g | g ⊤ = true} ∩ {g | g ⊥ = false} ∩
    (⋂ (a : B) (b : B), {g | g (a ⊓ b) = (g a && g b)}) ∩
    (⋂ (a : B) (b : B), {g | g (a ⊔ b) = (g a || g b)})

private lemma isClosed_indicatorConstraintSet :
    IsClosed (indicatorConstraintSet (B := B)) := by
  have hand : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have hor : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
  refine (((isClosed_eq (continuous_apply (⊤ : B)) continuous_const).inter
    (isClosed_eq (continuous_apply (⊥ : B)) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : B → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hand.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hpair : Continuous (fun g : B → Bool ↦ (g a, g b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hor.comp hpair)

private lemma range_indicator_eq :
    Set.range (indicator (B := B)) = indicatorConstraintSet (B := B) := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨U, rfl⟩
    exact ⟨⟨⟨by simp, by simp⟩, Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩,
      Set.mem_iInter₂.mpr fun a b ↦ Bool.eq_iff_iff.mpr (by simp)⟩
  · rintro ⟨⟨⟨htop, hbot⟩, hinf⟩, hsup⟩
    have hinf' : ∀ a b : B, g (a ⊓ b) = (g a && g b) := fun a b ↦ Set.mem_iInter₂.mp hinf a b
    have hsup' : ∀ a b : B, g (a ⊔ b) = (g a || g b) := fun a b ↦ Set.mem_iInter₂.mp hsup a b
    let φ : BoundedLatticeHom B Bool :=
      { toFun := g
        map_sup' := fun a b ↦ by rw [hsup']; cases g a <;> cases g b <;> rfl
        map_inf' := fun a b ↦ by rw [hinf']; cases g a <;> cases g b <;> rfl
        map_top' := htop
        map_bot' := hbot }
    let F := (BooleanAlgebra.primePFilterEquivBoolHom B).symm φ
    refine ⟨⟨F.val, F.property⟩, funext fun a ↦ Bool.eq_iff_iff.mpr ?_⟩
    rw [indicator_eq_true_iff, mem_mk]
    exact BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply φ a

/-- `StoneSpectrum.indicator` is a closed topological embedding into the Cantor cube `B → Bool`. -/
theorem isClosedEmbedding_indicator : Topology.IsClosedEmbedding (indicator (B := B)) where
  eq_induced := eq_induced_indicator (B := B)
  injective := indicator_injective
  isClosed_range := (range_indicator_eq (B := B)) ▸ isClosed_indicatorConstraintSet (B := B)

/-- Compactness of the Stone spectrum `StoneSpectrum B` (via Tychonoff's theorem on `B → Bool`). -/
instance instCompactSpace : CompactSpace (StoneSpectrum B) :=
  isClosedEmbedding_indicator.compactSpace

/-- Hausdorff separation of `StoneSpectrum B`. -/
instance instT2Space : T2Space (StoneSpectrum B) :=
  isClosedEmbedding_indicator.t2Space

/-- Zero-dimensionality of `StoneSpectrum B` (clopen basis). -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace (StoneSpectrum B) :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (by rintro _ ⟨a, rfl⟩; exact isClopen_basicSet a)
    isTopologicalBasis_range_basicSet

/-- `StoneSpectrum B` is nonempty if and only if the Boolean algebra `B` is nontrivial. -/
theorem nonempty_iff_nontrivial : Nonempty (StoneSpectrum B) ↔ Nontrivial B := by
  refine ⟨fun ⟨U⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ U.bot_notMem (h ▸ U.top_mem)⟩⟩, fun _ ↦ ?_⟩
  have hnotle : ¬ (⊤ : B) ≤ ⊥ := fun hle ↦ top_ne_bot (le_bot_iff.mp hle)
  obtain ⟨P, hP, -, -⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnotle
  exact ⟨⟨P, hP⟩⟩

end SpectrumTopology

/-! ### Algebraic Stone representation -/

section Representation

variable {B : Type*} [BooleanAlgebra B]

@[simp, grind =] theorem basicSet_subset_iff {a b : B} : basicSet a ⊆ basicSet b ↔ a ≤ b :=
  ⟨fun h ↦ Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ha ↦ @h ⟨P, hP⟩ ha,
    fun hab _ ha ↦ mem_of_le hab ha⟩

@[simp, grind =] theorem basicClopen_le_iff {a b : B} : basicClopen a ≤ basicClopen b ↔ a ≤ b :=
  basicSet_subset_iff

/-- `StoneSpectrum.basicSet` is injective. -/
theorem basicSet_injective : Function.Injective (basicSet (B := B)) :=
  fun _ _ h ↦ le_antisymm (basicSet_subset_iff.mp h.subset) (basicSet_subset_iff.mp h.superset)

/-- `StoneSpectrum.basicClopen` is injective. -/
theorem basicClopen_injective : Function.Injective (basicClopen (B := B)) :=
  fun _ _ h ↦ basicSet_injective (congrArg SetLike.coe h)

/-- Surjectivity of `StoneSpectrum.basicClopen` onto all clopen subsets of `StoneSpectrum B`,
proved by extracting a finite basic-set subcover of any compact clopen set. -/
theorem basicClopen_surjective : Function.Surjective (basicClopen (B := B)) := by
  intro K
  have hbasis : ∀ u : K, ∃ a : B, u.val ∈ basicSet a ∧ basicSet a ⊆ K := fun u ↦ by
    obtain ⟨_, ⟨a, rfl⟩, hu, haK⟩ :=
      isTopologicalBasis_range_basicSet.exists_subset_of_mem_open u.property K.isOpen
    exact ⟨a, hu, haK⟩
  choose a ha_mem ha_sub using hbasis
  obtain ⟨t, ht⟩ := K.isClosed.isCompact.elim_finite_subcover
    (fun u : K ↦ basicSet (a u)) (fun u ↦ isOpen_basicSet (a u))
    (fun U hU ↦ Set.mem_iUnion.mpr ⟨⟨U, hU⟩, ha_mem ⟨U, hU⟩⟩)
  refine ⟨t.sup a, TopologicalSpace.Clopens.ext ?_⟩
  rw [coe_basicClopen, basicSet_finsetSup]
  exact Set.Subset.antisymm (Set.iUnion₂_subset fun u _ ↦ ha_sub u) ht

variable (B) in
/-- Stone's algebraic representation theorem as an order isomorphism
$B \simeq_o \mathrm{Clopen}(\mathrm{Spec}_{\mathrm{B}}(B))$ sending $a \mapsto \widehat{a}$. -/
noncomputable def clopensOrderIso : B ≃o TopologicalSpace.Clopens (StoneSpectrum B) where
  toEquiv := Equiv.ofBijective basicClopen ⟨basicClopen_injective, basicClopen_surjective⟩
  map_rel_iff' := basicClopen_le_iff

/-- Forward evaluation of `StoneSpectrum.clopensOrderIso`. -/
@[simp, grind =] lemma clopensOrderIso_apply (a : B) : clopensOrderIso B a = basicClopen a := rfl

/-- Underlying set of `StoneSpectrum.clopensOrderIso B a`. -/
@[simp, grind =] lemma coe_clopensOrderIso_apply (a : B) :
    (clopensOrderIso B a : Set (StoneSpectrum B)) = basicSet a := rfl

/-- Membership characterization for `(StoneSpectrum.clopensOrderIso B).symm`: an ultrafilter `U`
contains `(clopensOrderIso B).symm K` if and only if `U ∈ K`. -/
@[simp, grind =] lemma mem_clopensOrderIso_symm_iff {K : TopologicalSpace.Clopens (StoneSpectrum B)}
    {U : StoneSpectrum B} :
    (clopensOrderIso B).symm K ∈ U ↔ U ∈ K := by
  rw [← mem_basicClopen, ← clopensOrderIso_apply, OrderIso.apply_symm_apply]

variable (B) in
/-- Stone's power-set representation homomorphism $B \to \mathcal{P}(\mathrm{Spec}_{\mathrm{B}}(B))$
sending $a \mapsto \widehat{a}$. -/
def setEmbedding : BoundedLatticeHom B (Set (StoneSpectrum B)) where
  toFun := basicSet
  map_sup' := basicSet_sup
  map_inf' := basicSet_inf
  map_top' := basicSet_top
  map_bot' := basicSet_bot

/-- Definitional unfolding of `StoneSpectrum.setEmbedding`. -/
@[simp, grind =] lemma setEmbedding_apply (a : B) : setEmbedding B a = basicSet a := rfl

/-- Stone's set-algebra representation theorem: `StoneSpectrum.setEmbedding B` is injective. -/
theorem setEmbedding_injective : Function.Injective (setEmbedding B) :=
  basicSet_injective

end Representation

end StoneSpectrum

/-! ### Contravariant functoriality and injective–surjective morphism duality -/

namespace TopologicalSpace.Clopens

section ComapHom

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Contravariant clopen pullback bounded lattice homomorphism
$g^* : \mathrm{Clopen}(Y) \to \mathrm{Clopen}(X)$ induced by a continuous map $g : C(X, Y)$,
bundling `TopologicalSpace.Clopens.comap g` as a `BoundedLatticeHom`. -/
def comapHom (g : C(X, Y)) : BoundedLatticeHom (Clopens Y) (Clopens X) where
  toFun := comap g
  map_sup' := comap_sup g
  map_inf' := comap_inf g
  map_top' := comap_top g
  map_bot' := comap_bot g

@[simp, grind =]
lemma comapHom_apply (g : C(X, Y)) (V : Clopens Y) : comapHom g V = comap g V := rfl

/-- Clopen pullback homomorphism along the identity continuous map is the identity homomorphism. -/
@[simp, grind =]
theorem comapHom_id : comapHom (ContinuousMap.id X) = BoundedLatticeHom.id (Clopens X) :=
  BoundedLatticeHom.ext fun V ↦ comap_id V

/-- Contravariant functoriality of `TopologicalSpace.Clopens.comapHom` under map composition. -/
@[simp, grind =] theorem comapHom_comp (h : C(Y, Z)) (g : C(X, Y)) :
    comapHom (h.comp g) = (comapHom g).comp (comapHom h) :=
  BoundedLatticeHom.ext fun W ↦ comap_comp h g W

end ComapHom

end TopologicalSpace.Clopens

namespace StoneSpectrum

section MorphismDuality

variable {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]

/-- Contravariant spectral pullback $f^* : C(\mathrm{Spec}_{\mathrm{B}}(B),
\mathrm{Spec}_{\mathrm{B}}(A))$ induced by a bounded lattice homomorphism $f : A \to B$, sending
$U \mapsto f^{-1}(U)$. -/
def comap (f : BoundedLatticeHom A B) : C(StoneSpectrum B, StoneSpectrum A) where
  toFun U :=
    { toPFilter := Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {a : A | f a ∈ U})
          ⟨⊤, show f ⊤ ∈ U by rw [map_top]; exact U.top_mem⟩
          (fun a ha b hb ↦ ⟨a ⊓ b, show f (a ⊓ b) ∈ U by
            rw [map_inf]; exact U.toPFilter.inf_mem ha hb, inf_le_left, inf_le_right⟩)
          (fun {a b} hab ha ↦ U.mem_of_le (OrderHomClass.mono f hab) ha)
      isPrime := by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun a b hba hb ha ↦ hb (U.mem_of_le (OrderHomClass.mono f hba) ha),
          ⟨⊥, fun h : f ⊥ ∈ U ↦ U.bot_notMem (by rwa [map_bot] at h)⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab : f (a ⊔ b) ∈ U ↦ ?_, le_sup_left, le_sup_right⟩⟩
        rw [map_sup, sup_mem_iff] at hab
        exact hab.elim ha hb }
  continuous_toFun := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact isOpen_basicSet (f a)

/-- Definitional characterization of `StoneSpectrum.comap` via its underlying filter carrier. -/
lemma comap_def (f : BoundedLatticeHom A B) (U : StoneSpectrum B) :
    ((comap f U : StoneSpectrum A) : Set A) = f ⁻¹' (U : Set B) := rfl

@[simp, grind =] lemma mem_comap {f : BoundedLatticeHom A B} {U : StoneSpectrum B} {a : A} :
    a ∈ comap f U ↔ f a ∈ U := Iff.rfl

/-- Spectral pullback along the identity homomorphism is the identity continuous map. -/
@[simp, grind =]
theorem comap_id : comap (BoundedLatticeHom.id A) = ContinuousMap.id (StoneSpectrum A) :=
  ContinuousMap.ext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl

/-- Contravariant functoriality of `StoneSpectrum.comap` under homomorphism composition. -/
@[simp, grind =] theorem comap_comp (g : BoundedLatticeHom B C) (f : BoundedLatticeHom A B) :
    comap (g.comp f) = (comap f).comp (comap g) :=
  ContinuousMap.ext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl

/-- Preimage of a basic set under `StoneSpectrum.comap f` is the basic set of `f a`. -/
@[simp, grind =] theorem preimage_basicSet_comap (f : BoundedLatticeHom A B) (a : A) :
    comap f ⁻¹' basicSet a = basicSet (f a) := rfl

/-- Pullback of a basic clopen set along `StoneSpectrum.comap f` is `basicClopen (f a)`. -/
@[simp, grind =] theorem clopens_comap_comap_basicClopen (f : BoundedLatticeHom A B) (a : A) :
    TopologicalSpace.Clopens.comap (comap f) (basicClopen a) = basicClopen (f a) := by
  ext U
  simp

/-- Naturality of Stone's clopen representation with respect to `StoneSpectrum.comap` and
`TopologicalSpace.Clopens.comap`. -/
theorem clopens_comap_comap_clopensOrderIso (f : BoundedLatticeHom A B) (a : A) :
    TopologicalSpace.Clopens.comap (comap f) (clopensOrderIso A a) =
      clopensOrderIso B (f a) :=
  clopens_comap_comap_basicClopen f a

/-- Pushforward filter on `B` generated by the image `f '' P` of an order filter `P` on `A`. -/
private def mapPFilter (f : BoundedLatticeHom A B) (P : Order.PFilter A) : Order.PFilter B :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {b : B | ∃ p ∈ P, f p ≤ b})
      ⟨⊤, ⊤, P.top_mem, le_top⟩
      (fun y₁ ⟨p₁, hp₁, hy₁⟩ y₂ ⟨p₂, hp₂, hy₂⟩ ↦
        ⟨y₁ ⊓ y₂, ⟨p₁ ⊓ p₂, P.inf_mem hp₁ hp₂,
          (map_inf f p₁ p₂).le.trans (inf_le_inf hy₁ hy₂)⟩, inf_le_left, inf_le_right⟩)
      (fun h ⟨p, hp, hy₁⟩ ↦ ⟨p, hp, hy₁.trans h⟩)

private lemma comap_eq_of_mapPFilter_le {f : BoundedLatticeHom A B} {P : StoneSpectrum A}
    {U : StoneSpectrum B} (hle : mapPFilter f P.toPFilter ≤ U.toPFilter) :
    comap f U = P := by
  apply StoneSpectrum.ext
  exact (Order.PFilter.eq_of_le_of_isPrime P.isPrime (comap f U).isPrime.isProper
    fun p hp ↦ mem_comap.mpr (hle ⟨p, hp, le_rfl⟩)).symm

/-- Unconditional surjective–injective duality: the spectral pullback `StoneSpectrum.comap f` is
surjective if and only if the bounded lattice homomorphism `f : A → B` is injective. -/
theorem surjective_comap_iff_injective (f : BoundedLatticeHom A B) :
    Function.Surjective (comap f) ↔ Function.Injective f := by
  refine ⟨fun hsurj a₁ a₂ hfa ↦ ?_, fun hinj P ↦ ?_⟩
  · have hall : ∀ P : Order.PFilter A, P.IsPrime → (a₁ ∈ P ↔ a₂ ∈ P) := fun P hP ↦ by
      obtain ⟨U, hU⟩ := hsurj ⟨P, hP⟩
      have h1 : a₁ ∈ (⟨P, hP⟩ : StoneSpectrum A) ↔ f a₁ ∈ U := by rw [← hU, mem_comap]
      have h2 : a₂ ∈ (⟨P, hP⟩ : StoneSpectrum A) ↔ f a₂ ∈ U := by rw [← hU, mem_comap]
      exact h1.trans ((by rw [hfa] : f a₁ ∈ U ↔ f a₂ ∈ U).trans h2.symm)
    exact le_antisymm
      (Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ↦ (hall P hP).mp)
      (Order.PFilter.le_iff_forall_isPrime_mem.mpr fun P hP ↦ (hall P hP).mpr)
  · have hdisj :
        Disjoint (mapPFilter f P.toPFilter : Set B) (Order.Ideal.principal (⊥ : B) : Set B) := by
      rw [Set.disjoint_left]
      rintro y ⟨p, hpP, hpy⟩ hybot
      have hfp : f p = f ⊥ :=
        le_bot_iff.mp (hpy.trans (Order.Ideal.mem_principal.mp hybot)) |>.trans (map_bot f).symm
      exact P.bot_notMem (hinj hfp ▸ hpP)
    obtain ⟨U₀, hU₀, hle, -⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    exact ⟨⟨U₀, hU₀⟩, comap_eq_of_mapPFilter_le hle⟩

/-- Unconditional injective–surjective duality: the spectral pullback `StoneSpectrum.comap f` is
injective if and only if the bounded lattice homomorphism `f : A → B` is surjective. -/
theorem injective_comap_iff_surjective (f : BoundedLatticeHom A B) :
    Function.Injective (comap f) ↔ Function.Surjective f := by
  refine ⟨fun hinj b ↦ ?_, fun hsurj U₁ U₂ hU ↦ ?_⟩
  · by_contra hb
    let F₀ : Order.PFilter A := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : A | b ≤ f a}) ⟨⊤, by simp⟩
        (fun a₁ ha₁ a₂ ha₂ ↦ ⟨a₁ ⊓ a₂, by
          rw [Set.mem_ofPred_eq, map_inf]; exact le_inf ha₁ ha₂, inf_le_left, inf_le_right⟩)
        (fun h ha₁ ↦ ha₁.trans (OrderHomClass.mono f h))
    let I₀ : Order.Ideal A :=
      { carrier := {a : A | f a ≤ b}
        lower' := fun _ _ h ha₂ ↦ (OrderHomClass.mono f h).trans ha₂
        nonempty' := ⟨⊥, by simp⟩
        directed' := fun a₁ ha₁ a₂ ha₂ ↦
          ⟨a₁ ⊔ a₂, by rw [Set.mem_ofPred_eq, map_sup]; exact sup_le ha₁ ha₂,
            le_sup_left, le_sup_right⟩ }
    have hdisj₀ : Disjoint (F₀ : Set A) (I₀ : Set A) :=
      Set.disjoint_left.mpr fun a haF haI ↦ hb ⟨a, le_antisymm haI haF⟩
    obtain ⟨Q₀, hQ₀, hF₀Q, hQI₀⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj₀
    let Q : StoneSpectrum A := ⟨Q₀, hQ₀⟩
    have hdisj₁ :
        Disjoint (mapPFilter f Q.toPFilter : Set B) (Order.Ideal.principal bᶜ : Set B) := by
      rw [Set.disjoint_left]
      rintro y ⟨q, hqQ, hqy⟩ hybc
      have hbfqc : b ≤ f qᶜ := by
        rw [map_compl]
        exact le_compl_iff_le_compl.mpr (hqy.trans (Order.Ideal.mem_principal.mp hybc))
      exact (Q.compl_mem_iff.mp (hF₀Q hbfqc)) hqQ
    have hdisj₂ :
        Disjoint (mapPFilter f Q.toPFilter : Set B) (Order.Ideal.principal b : Set B) :=
      Set.disjoint_left.mpr fun y ⟨q, hqQ, hqy⟩ hyb ↦
        Set.disjoint_left.mp hQI₀ hqQ (hqy.trans (Order.Ideal.mem_principal.mp hyb))
    obtain ⟨U₁, hU₁, hle₁, hU₁bc⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj₁
    obtain ⟨U₂, hU₂, hle₂, hU₂b⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj₂
    let S₁ : StoneSpectrum B := ⟨U₁, hU₁⟩
    let S₂ : StoneSpectrum B := ⟨U₂, hU₂⟩
    have hS : S₁ = S₂ := hinj ((comap_eq_of_mapPFilter_le hle₁).trans
      (comap_eq_of_mapPFilter_le hle₂).symm)
    have hbS₁ : b ∈ S₁ := by
      by_contra hb₁
      exact Set.disjoint_right.mp hU₁bc Order.Ideal.mem_principal_self (S₁.compl_mem_iff.mpr hb₁)
    have hbS₂ : b ∉ S₂ := Set.disjoint_right.mp hU₂b Order.Ideal.mem_principal_self
    exact hbS₂ (hS ▸ hbS₁)
  · refine SetLike.ext fun b ↦ ?_
    obtain ⟨a, rfl⟩ := hsurj b
    simpa [mem_comap] using SetLike.ext_iff.mp hU a

end MorphismDuality

/-! ### Spatial Stone duality and separation witnesses -/

section SpatialDuality

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- Point evaluation $\varepsilon_X(x) = \{V \in \mathrm{Clopen}(X) \mid x \in V\} \in
\mathrm{Spec}_{\mathrm{B}}(\mathrm{Clopen}(X))$ sending a point of a topological space `X` to its
clopen point ultrafilter. -/
def evalPoint (x : X) : StoneSpectrum (TopologicalSpace.Clopens X) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {V : TopologicalSpace.Clopens X | x ∈ V}) ⟨⊤, trivial⟩
      (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
      (fun hUV hU ↦ hUV hU)
  isPrime := ⟨⟨fun _ _ hUV hV hU ↦ hV (hUV hU), ⟨⊥, id⟩,
    fun U hU V hV ↦ ⟨U ⊔ V, fun hUV ↦ hUV.elim hU hV, le_sup_left, le_sup_right⟩⟩⟩

/-- Definitional characterization of `StoneSpectrum.evalPoint` via its underlying set carrier. -/
lemma evalPoint_def (x : X) :
    ((evalPoint X x : StoneSpectrum (TopologicalSpace.Clopens X)) :
      Set (TopologicalSpace.Clopens X)) = {V | x ∈ V} := rfl

@[simp, grind =] lemma mem_evalPoint {x : X} {V : TopologicalSpace.Clopens X} :
    V ∈ evalPoint X x ↔ x ∈ V := Iff.rfl

@[simp, grind =] lemma preimage_basicSet_evalPoint (V : TopologicalSpace.Clopens X) :
    evalPoint X ⁻¹' basicSet V = (V : Set X) := rfl

/-- Point evaluation `StoneSpectrum.evalPoint X` is continuous on any topological space `X`. -/
theorem continuous_evalPoint : Continuous (evalPoint X) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨V, rfl⟩
  exact V.isOpen

variable (X) in
/-- Bundled continuous point evaluation map
$C(X, \mathrm{Spec}_{\mathrm{B}}(\mathrm{Clopen}(X)))$. -/
def evalContinuousMap : C(X, StoneSpectrum (TopologicalSpace.Clopens X)) where
  toFun := evalPoint X
  continuous_toFun := continuous_evalPoint

@[simp, grind =]
lemma evalContinuousMap_apply (x : X) : evalContinuousMap X x = evalPoint X x := rfl

/-- On any compact Hausdorff totally disconnected space `X`, `StoneSpectrum.evalPoint X` is
injective because distinct points are separated by clopen subsets. -/
theorem evalPoint_injective [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    Function.Injective (evalPoint X) := by
  intro x y hxy
  by_contra hne
  obtain ⟨U, hUcl, hxU, hyU⟩ := exists_isClopen_of_totally_separated hne
  let V : TopologicalSpace.Clopens X := ⟨U, hUcl⟩
  have hxV : V ∈ evalPoint X x := mem_evalPoint.mpr hxU
  rw [hxy, mem_evalPoint] at hxV
  exact hyU hxV

/-- On any compact space `X`, `StoneSpectrum.evalPoint X` is surjective: the closed sets in any
clopen ultrafilter satisfy the finite intersection property and therefore contain a common point. -/
theorem evalPoint_surjective [CompactSpace X] :
    Function.Surjective (evalPoint X) := by
  intro U
  let ι := {V : TopologicalSpace.Clopens X // V ∈ U}
  have _ : Nonempty ι := ⟨⟨⊤, U.top_mem⟩⟩
  have hdir : Directed (· ≥ ·) (fun v : ι ↦ (v.val : Set X)) := by
    rintro ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩
    exact ⟨⟨V₁ ⊓ V₂, U.toPFilter.inf_mem hV₁ hV₂⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  have hne : ∀ v : ι, (v.val : Set X).Nonempty := by
    rintro ⟨V, hV⟩
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    have hVbot : V = ⊥ := TopologicalSpace.Clopens.ext hemp
    exact U.bot_notMem (hVbot ▸ hV)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun v : ι ↦ (v.val : Set X)) hdir hne (fun v ↦ v.val.isClosed.isCompact)
        (fun v ↦ v.val.isClosed)
  refine ⟨x, StoneSpectrum.ext ?_⟩
  exact (Order.PFilter.eq_of_le_of_isPrime U.isPrime (evalPoint X x).isPrime.isProper
    fun V hV ↦ mem_evalPoint.mpr (Set.mem_iInter.mp hx ⟨V, hV⟩)).symm

variable (X) in
/-- Spatial Stone duality: for every compact Hausdorff totally disconnected space `X`, point
evaluation `StoneSpectrum.evalPoint X` is a homeomorphism
$X \simeq_{\mathrm{t}} \mathrm{Spec}_{\mathrm{B}}(\mathrm{Clopen}(X))$. -/
noncomputable def evalHomeomorph [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    X ≃ₜ StoneSpectrum (TopologicalSpace.Clopens X) :=
  let e : X ≃ StoneSpectrum (TopologicalSpace.Clopens X) :=
    Equiv.ofBijective (evalPoint X) ⟨evalPoint_injective, evalPoint_surjective⟩
  { toEquiv := e
    continuous_toFun := continuous_evalPoint
    continuous_invFun :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e) continuous_evalPoint }

@[simp, grind =]
lemma evalHomeomorph_apply [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] (x : X) :
    evalHomeomorph X x = evalPoint X x := rfl

@[simp, grind =]
lemma evalPoint_evalHomeomorph_symm [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (U : StoneSpectrum (TopologicalSpace.Clopens X)) :
    evalPoint X ((evalHomeomorph X).symm U) = U :=
  (evalHomeomorph X).apply_symm_apply U

@[simp, grind =]
lemma evalHomeomorph_symm_evalPoint [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (x : X) :
    (evalHomeomorph X).symm (evalPoint X x) = x :=
  (evalHomeomorph X).symm_apply_apply x

end SpatialDuality

/-! ### Nontrivial witnesses and separation examples -/

section Witnesses

/-- Positive witness: on the nontrivial four-element Boolean algebra `Bool × Bool`, the principal
filter generated by `(true, false)` is a Boolean ultrafilter. -/
theorem isUltrafilter_principal_bool_prod :
    (Order.PFilter.principal (true, false) : Order.PFilter (Bool × Bool)).IsUltrafilter where
  isProper := Order.PFilter.isProper_of_notMem (x := (false, false)) (by simp)
  mem_or_compl := fun ⟨b₁, b₂⟩ ↦ by
    cases b₁
    · refine Or.inr ?_
      rw [Order.PFilter.mem_principal]
      exact ⟨le_top, bot_le⟩
    · refine Or.inl ?_
      rw [Order.PFilter.mem_principal]
      exact ⟨le_rfl, bot_le⟩

/-- Negative witness: on the nontrivial four-element Boolean algebra `Bool × Bool`, the minimal
proper filter `Order.PFilter.principal (true, true)` is proper yet not an ultrafilter. -/
theorem not_isUltrafilter_principal_top_bool_prod :
    (Order.PFilter.principal (true, true) : Order.PFilter (Bool × Bool)).IsProper ∧
      ¬ (Order.PFilter.principal (true, true) : Order.PFilter (Bool × Bool)).IsUltrafilter := by
  refine ⟨Order.PFilter.isProper_of_notMem (x := (false, false)) (by simp), fun h ↦ ?_⟩
  rcases h.mem_or_compl (true, false) with h1 | h2
  · rw [Order.PFilter.mem_principal, Prod.mk_le_mk] at h1
    exact Bool.false_ne_true (eq_top_iff.mpr h1.2)
  · rw [Order.PFilter.mem_principal] at h2
    have hfst : (⊤ : Bool) ≤ (⊤ : Bool)ᶜ := h2.1
    rw [compl_top] at hfst
    exact top_ne_bot (le_bot_iff.mp hfst)

/-- Existential positive witness: `Order.PFilter.IsUltrafilter` is satisfiable on a nontrivial
Boolean algebra. -/
theorem exists_nontrivial_isUltrafilter :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (F : Order.PFilter B),
      F.IsUltrafilter :=
  ⟨Bool × Bool, inferInstance, inferInstance, Order.PFilter.principal (true, false),
    isUltrafilter_principal_bool_prod⟩

/-- Existential non-tautology witness: on a nontrivial Boolean algebra, there exists a proper
order filter that is not an ultrafilter. -/
theorem exists_nontrivial_isProper_not_isUltrafilter :
    ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B) (F : Order.PFilter B),
      F.IsProper ∧ ¬ F.IsUltrafilter :=
  ⟨Bool × Bool, inferInstance, inferInstance, Order.PFilter.principal (true, true),
    not_isUltrafilter_principal_top_bool_prod⟩

/-- Positive spatial witness: discrete `Bool` is a nontrivial compact Hausdorff totally
disconnected Stone space on which `StoneSpectrum.evalPoint` is a homeomorphism. -/
theorem exists_nontrivial_stoneSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TotallyDisconnectedSpace X) (_ : Nontrivial X),
      Function.Bijective (evalPoint X) :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (evalHomeomorph Bool).bijective⟩

/-- Separation witness: the two-point indiscrete space `(Bool, ⊤)` is a nontrivial compact
topological space that fails `TotallyDisconnectedSpace` and on which `StoneSpectrum.evalPoint` is
not injective (`evalPoint Bool false = evalPoint Bool true`). -/
theorem exists_nontrivial_compact_not_totallyDisconnected_not_injective_evalPoint :
    ∃ (X : Type) (t : TopologicalSpace X),
      @CompactSpace X t ∧ Nontrivial X ∧ ¬ @TotallyDisconnectedSpace X t ∧
        ¬ Function.Injective (@evalPoint X t) := by
  let tInd : TopologicalSpace Bool := ⊤
  refine ⟨Bool, tInd, @Finite.compactSpace Bool tInd inferInstance, inferInstance,
    fun htd ↦ ?_, fun hinj ↦ ?_⟩
  · have huniv : @IsPreconnected Bool tInd Set.univ := by
      refine fun u v hu hv _ ⟨_, _, hxu⟩ ⟨_, _, hyv⟩ ↦ ?_
      rcases (@TopologicalSpace.isOpen_top_iff Bool u).mp hu with rfl | rfl
      · exact False.elim hxu
      · rcases (@TopologicalSpace.isOpen_top_iff Bool v).mp hv with rfl | rfl
        · exact False.elim hyv
        · exact ⟨true, trivial, trivial, trivial⟩
    have hsub : (Set.univ : Set Bool).Subsingleton :=
      @TotallyDisconnectedSpace.isTotallyDisconnected_univ Bool tInd htd Set.univ
        Set.Subset.rfl huniv
    exact Bool.false_ne_true (hsub trivial trivial)
  · have heq : @evalPoint Bool tInd false = @evalPoint Bool tInd true := by
      apply @SetLike.ext _ _ (@instSetLike (@TopologicalSpace.Clopens Bool tInd) _)
      intro V
      change false ∈ V.carrier ↔ true ∈ V.carrier
      rcases (@TopologicalSpace.isOpen_top_iff Bool V.carrier).mp V.isClopen'.isOpen with h0 | h1
      · simp [h0]
      · simp [h1]
    exact Bool.false_ne_true (hinj heq)

end Witnesses

end StoneSpectrum
