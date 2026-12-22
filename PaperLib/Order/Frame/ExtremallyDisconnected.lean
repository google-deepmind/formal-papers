module

public import PaperLib.Order.Frame.Point
public import Mathlib.Topology.Algebra.Module.PerfectSpace
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sublocale Closure, Fitting, Isolated Points, and Extremally Disconnected Frames

In the coframe `Sublocale L` of a frame `L` (`[Order.Frame L]`), intersecting all closed supersets
of a sublocale `S` defines its localic closure `Sublocale.closure S`, while intersecting all open
supersets of `S` defines its fitting `Sublocale.fitting S` (`Sublocale.IsFitted`). Simultaneously,
codense sublocales `Sublocale.codenseSublocale p` attached to meet-prime elements `p : L` have
two-element carriers `{⊤, p}`, enabling point-free formulations of isolated localic points
(`Order.IsIsolatedPoint`, `Locale.PT.IsIsolated`, `Order.HasNoIsolatedPoints`) and extremally
disconnected (De Morgan) frames (`Order.IsExtremallyDisconnectedFrame`).

## Main declarations

- `Nucleus.openNucleus_inf`, `Sublocale.closedSublocale_sSup`, `Sublocale.closedSublocale_iSup`,
  `Sublocale.closedSublocale_inf_eq_sup`, `Sublocale.openSublocale_sSup`,
  `Sublocale.openSublocale_iSup`, `Sublocale.openSublocale_inf`, `Sublocale.toNucleus_himp_eq`,
  `Sublocale.restrict_coe_himp_eq`: coframe join/meet laws for closed and open sublocales and
  Heyting implication invariance along nuclei.
- `Sublocale.closure`, `Sublocale.closure_eq_closedSublocale_sInf`,
  `Sublocale.closure_eq_closedSublocale_toNucleus_bot`, `Sublocale.closure_openSublocale`,
  `Sublocale.closure_eq_top_iff_isDense`, `Sublocale.IsDense.coe_compl`, `Sublocale.IsDense.sInf`,
  `Sublocale.IsDense.iInf`: localic closure of sublocales and characterizations of density.
- `Sublocale.fitting`, `Sublocale.IsFitted`, `Sublocale.isFitted_iff_exists_sInf_openSublocale`,
  `Sublocale.isFitted_openSublocale`, `Sublocale.IsFitted.sInf`, `Sublocale.IsFitted.iInf`,
  `Sublocale.isFitted_fitting`, `Sublocale.fitting_idem`: fitting hull of sublocales and fitted
  sublocales.
- `FrameHom.IsDense`, `FrameHom.IsNearlyOpen`, `FrameHom.IsDense.isNearlyOpen_of_surjective`,
  `Sublocale.isDense_restrict_iff`, `Sublocale.IsDense.isNearlyOpen_restrict`,
  `Sublocale.ptOrderIsoPrimeMem`, `Sublocale.isEmpty_pt_iff`: dense and nearly open frame
  homomorphisms and order isomorphism between `Locale.PT S` and `{p : L // InfPrime p ∧ p ∈ S}ᵒᵈ`.
- `Sublocale.coe_codenseSublocale_of_infPrime`, `Sublocale.infPrime_iff_coe_codenseSublocale`,
  `Sublocale.infPrime_mem_openSublocale_iff`, `Order.IsIsolatedPoint`, `Locale.PT.IsIsolated`,
  `Order.HasNoIsolatedPoints`, `Order.instHasNoIsolatedPointsOfIsEmptyPT`,
  `TopologicalSpace.Opens.isIsolatedPoint_primeElement_of_isOpen_singleton`,
  `TopologicalSpace.Opens.hasNoIsolatedPoints_iff_perfectSpace`,
  `TopologicalSpace.Opens.instHasNoIsolatedPoints`: two-element codense sublocales of meet-primes,
  meet-prime membership in open sublocales, isolated localic points, absence of isolated points on
  pointless frames, and equivalence with `PerfectSpace X` for `T₀` spaces.
- `Order.IsExtremallyDisconnectedFrame`,
  `Order.isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl`,
  `Order.isExtremallyDisconnectedFrame_iff_closure_openSublocale_eq_compl_compl`,
  `Order.isExtremallyDisconnectedFrame_iff_forall_exists_closure_openSublocale_eq`,
  `Order.instIsExtremallyDisconnectedFrameOfCompleteBooleanAlgebra`,
  `TopologicalSpace.Opens.isExtremallyDisconnectedFrame_iff`,
  `TopologicalSpace.Opens.instIsExtremallyDisconnectedFrame`: extremally disconnected frames, their
  algebraic and sublocale-closure characterizations, and topological conservativity.
- `Order.instIsExtremallyDisconnectedFrameFinThree`,
  `TopologicalSpace.Opens.not_isExtremallyDisconnectedFrame_real`,
  `Sublocale.not_isFitted_closedSublocale_one_fin_three`,
  `TopologicalSpace.Opens.hasNoIsolatedPoints_real`, `Order.not_hasNoIsolatedPoints_bool`: concrete
  `[Nontrivial]` witnesses on `Fin 3`, `TopologicalSpace.Opens ℝ`, and `Bool`.

## References

* Igor Arrieta, *The DeMorganization of a locale*, arXiv:2406.12486 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Nucleus and sublocale lattice / Heyting supplements -/

namespace Nucleus

section Frame

variable {L : Type*} [Order.Frame L]

/-- `Nucleus.openNucleus` sends binary meets in `L` to binary joins in `Nucleus L`. -/
theorem openNucleus_inf (a b : L) :
    openNucleus (a ⊓ b) = openNucleus a ⊔ openNucleus b := by
  refine le_antisymm ?_
    (sup_le (openNucleus_le_openNucleus_iff.mpr inf_le_left)
      (openNucleus_le_openNucleus_iff.mpr inf_le_right))
  set j : Nucleus L := openNucleus a ⊔ openNucleus b
  have ha : openNucleus a ≤ j := le_sup_left
  have hb : openNucleus b ≤ j := le_sup_right
  intro x
  calc (a ⊓ b) ⇨ x
    _ = a ⇨ b ⇨ x := (himp_himp a b x).symm
    _ ≤ a ⇨ j x := himp_le_himp_left (hb x)
    _ = openNucleus a (j x) := rfl
    _ ≤ j (j x) := ha (j x)
    _ = j x := j.idempotent x

end Frame

end Nucleus

namespace Sublocale

section LatticeAndHeyting

variable {L : Type*} [Order.Frame L]

/-- `Sublocale.closedSublocale` sends arbitrary joins in `L` to intersections in `Sublocale L`. -/
theorem closedSublocale_sSup (s : Set L) :
    closedSublocale (sSup s) = sInf (closedSublocale '' s) := by
  ext x
  simp only [mem_closedSublocale_iff, sSup_le_iff, mem_sInf, Set.forall_mem_image]

/-- `Sublocale.closedSublocale` sends indexed joins in `L` to indexed meets in `Sublocale L`. -/
theorem closedSublocale_iSup {ι : Sort*} (f : ι → L) :
    closedSublocale (⨆ i, f i) = ⨅ i, closedSublocale (f i) := by
  rw [iSup, closedSublocale_sSup, sInf_image, iInf_range]

/-- `Sublocale.closedSublocale` sends binary meets in `L` to binary joins in `Sublocale L`. -/
theorem closedSublocale_inf_eq_sup (a b : L) :
    closedSublocale (a ⊓ b) = closedSublocale a ⊔ closedSublocale b := by
  rw [closedSublocale_def, Nucleus.closedNucleus_inf]
  exact (nucleusIsoSublocale (X := L)).map_sup (OrderDual.toDual (Nucleus.closedNucleus a))
    (OrderDual.toDual (Nucleus.closedNucleus b))

/-- `Sublocale.openSublocale` preserves arbitrary joins from `L` into `Sublocale L`. -/
theorem openSublocale_sSup (s : Set L) :
    openSublocale (sSup s) = sSup (openSublocale '' s) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [← toNucleus_le_toNucleus, toNucleus_openSublocale, Nucleus.openNucleus_sSup]
    refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← toNucleus_openSublocale, toNucleus_le_toNucleus]
    exact le_sSup (Set.mem_image_of_mem openSublocale ha)
  · rintro _ ⟨a, ha, rfl⟩
    exact openSublocale_le_openSublocale_iff.mpr (le_sSup ha)

/-- `Sublocale.openSublocale` preserves indexed joins from `L` into `Sublocale L`. -/
theorem openSublocale_iSup {ι : Sort*} (f : ι → L) :
    openSublocale (⨆ i, f i) = ⨆ i, openSublocale (f i) := by
  rw [iSup, openSublocale_sSup, sSup_image, iSup_range]

/-- `Sublocale.openSublocale` preserves binary meets from `L` into `Sublocale L`. -/
theorem openSublocale_inf (a b : L) :
    openSublocale (a ⊓ b) = openSublocale a ⊓ openSublocale b := by
  ext x
  simp only [mem_openSublocale_iff, mem_inf]
  refine ⟨fun h ↦ ⟨le_antisymm ?_ le_himp, le_antisymm ?_ le_himp⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · exact (himp_le_himp_right inf_le_left).trans_eq h
  · exact (himp_le_himp_right inf_le_right).trans_eq h
  · rw [← himp_himp, hb, ha]

/-- Heyting implication into an element `s ∈ S` is invariant under applying `S.toNucleus` to the
antecedent. -/
theorem toNucleus_himp_eq {S : Sublocale L} (a : L) {s : L} (hs : s ∈ S) :
    S.toNucleus a ⇨ s = a ⇨ s := by
  refine le_antisymm (himp_le_himp_right S.toNucleus.le_apply) ?_
  rw [le_himp_comm]
  have hmem : (a ⇨ s) ⇨ s ∈ S := S.himp_mem hs
  have hfix : S.toNucleus ((a ⇨ s) ⇨ s) = (a ⇨ s) ⇨ s := by
    rw [toNucleus_apply, restrict_of_mem hmem]
  calc S.toNucleus a
    _ ≤ S.toNucleus ((a ⇨ s) ⇨ s) := S.toNucleus.monotone (le_himp_comm.mp le_rfl)
    _ = (a ⇨ s) ⇨ s := hfix

/-- Heyting implication in `L` from `(S.restrict a : L)` into `(s : L)` for `s : S` agrees with
`a ⇨ (s : L)`. -/
theorem restrict_coe_himp_eq (S : Sublocale L) (a : L) (s : S) :
    (S.restrict a : L) ⇨ (s : L) = a ⇨ (s : L) := by
  rw [← toNucleus_apply]
  exact S.toNucleus_himp_eq a s.property

end LatticeAndHeyting

/-! ### Sublocale closure and fitting -/

section ClosureAndFitting

variable {L : Type*} [Order.Frame L]

/-- The localic closure of a sublocale `S : Sublocale L`, defined as the intersection of all closed
sublocales containing `S`. -/
def closure (S : Sublocale L) : Sublocale L :=
  sInf {C : Sublocale L | (∃ a : L, C = closedSublocale a) ∧ S ≤ C}

/-- Unfolding equation for `Sublocale.closure`. -/
lemma closure_def (S : Sublocale L) :
    S.closure = sInf {C : Sublocale L | (∃ a : L, C = closedSublocale a) ∧ S ≤ C} := rfl

private lemma le_closedSublocale_iff_le_sInf {S : Sublocale L} {a : L} :
    S ≤ closedSublocale a ↔ a ≤ sInf (S : Set L) := by
  rw [← SetLike.coe_subset_coe, coe_closedSublocale, le_sInf_iff]
  rfl

/-- The closure of a sublocale `S` equals `Sublocale.closedSublocale (sInf (S : Set L))`. -/
theorem closure_eq_closedSublocale_sInf (S : Sublocale L) :
    S.closure = closedSublocale (sInf (S : Set L)) := by
  rw [closure_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · exact sInf_le ⟨⟨sInf (S : Set L), rfl⟩, le_closedSublocale_iff_le_sInf.mpr le_rfl⟩
  · rintro _ ⟨⟨a, rfl⟩, hS⟩
    exact closedSublocale_le_closedSublocale_iff.mpr (le_closedSublocale_iff_le_sInf.mp hS)

/-- The closure of a sublocale `S` equals `Sublocale.closedSublocale (S.toNucleus ⊥)`. -/
theorem closure_eq_closedSublocale_toNucleus_bot (S : Sublocale L) :
    S.closure = closedSublocale (S.toNucleus ⊥) := by
  rw [closure_eq_closedSublocale_sInf, toNucleus_bot_eq_sInf]

/-- Every sublocale is contained in its localic closure. -/
theorem le_closure (S : Sublocale L) : S ≤ S.closure :=
  le_sInf fun _ hC ↦ hC.2

/-- Localic closure `Sublocale.closure` is monotone on `Sublocale L`. -/
theorem closure_mono : Monotone (closure (L := L)) :=
  fun _ _ hST ↦ le_sInf fun _ ⟨hC, hTC⟩ ↦ sInf_le ⟨hC, hST.trans hTC⟩

/-- Closed sublocales are fixed by `Sublocale.closure`. -/
@[simp]
theorem closure_closedSublocale (a : L) : (closedSublocale a).closure = closedSublocale a :=
  le_antisymm (sInf_le ⟨⟨a, rfl⟩, le_rfl⟩) (closedSublocale a).le_closure

/-- `Sublocale.closure` is idempotent. -/
@[simp]
theorem closure_idem (S : Sublocale L) : S.closure.closure = S.closure := by
  rw [closure_eq_closedSublocale_sInf S, closure_closedSublocale]

/-- `S.closure` is the least closed sublocale containing `S`. -/
theorem closure_le_closedSublocale_iff {S : Sublocale L} {a : L} :
    S.closure ≤ closedSublocale a ↔ S ≤ closedSublocale a :=
  ⟨S.le_closure.trans, fun h ↦ (closure_mono h).trans_eq (closure_closedSublocale a)⟩

/-- The closure of the open sublocale `Sublocale.openSublocale a` is
`Sublocale.closedSublocale (aᶜ)`. -/
@[simp]
theorem closure_openSublocale (a : L) : (openSublocale a).closure = closedSublocale (aᶜ) := by
  rw [closure_eq_closedSublocale_toNucleus_bot, toNucleus_openSublocale,
    Nucleus.openNucleus_apply, himp_bot]

/-- A sublocale `S` has closure `⊤` if and only if `sInf (S : Set L) = ⊥`. -/
theorem closure_eq_top_iff_sInf_eq_bot {S : Sublocale L} :
    S.closure = ⊤ ↔ sInf (S : Set L) = ⊥ := by
  have hbot : closedSublocale (⊥ : L) = ⊤ := by ext x; simp
  rw [closure_eq_closedSublocale_sInf, ← hbot]
  exact ⟨fun h ↦ le_bot_iff.mp (closedSublocale_le_closedSublocale_iff.mp h.ge),
    fun h ↦ h ▸ rfl⟩

/-- A sublocale `S` has closure `⊤` if and only if `S` is dense. -/
theorem closure_eq_top_iff_isDense {S : Sublocale L} : S.closure = ⊤ ↔ S.IsDense := by
  rw [closure_eq_top_iff_sInf_eq_bot, ← toNucleus_bot_eq_sInf, ← isDense_toNucleus_iff,
    Nucleus.isDense_iff]

/-- In a dense sublocale `S`, the internal pseudocomplement of `s : S` agrees with `(s : L)ᶜ` in
`L`. -/
theorem IsDense.coe_compl {S : Sublocale L} (hS : S.IsDense) (s : S) :
    ((sᶜ : S) : L) = (s : L)ᶜ := by
  rw [coe_compl_carrier, Nucleus.isDense_iff.mp (isDense_toNucleus_iff.mpr hS), himp_bot]

/-- An arbitrary infimum of dense sublocales in `Sublocale L` is dense. -/
theorem IsDense.sInf {𝒜 : Set (Sublocale L)} (h : ∀ S ∈ 𝒜, S.IsDense) : (sInf 𝒜).IsDense :=
  mem_sInf.mpr h

/-- An indexed infimum of dense sublocales in `Sublocale L` is dense. -/
theorem IsDense.iInf {ι : Sort*} {f : ι → Sublocale L} (h : ∀ i, (f i).IsDense) :
    (⨅ i, f i).IsDense :=
  mem_iInf.mpr h

/-- The fitting `Sublocale.fitting S` of a sublocale `S : Sublocale L`, defined as the intersection
of all open sublocales containing `S`. -/
def fitting (S : Sublocale L) : Sublocale L :=
  sInf {U : Sublocale L | (∃ a : L, U = openSublocale a) ∧ S ≤ U}

/-- Unfolding equation for `Sublocale.fitting`. -/
lemma fitting_def (S : Sublocale L) :
    S.fitting = sInf {U : Sublocale L | (∃ a : L, U = openSublocale a) ∧ S ≤ U} := rfl

/-- A sublocale `S : Sublocale L` is fitted if `S = S.fitting`. -/
def IsFitted (S : Sublocale L) : Prop := S = S.fitting

/-- Unfolding equation for `Sublocale.IsFitted`. -/
lemma isFitted_def (S : Sublocale L) : S.IsFitted = (S = S.fitting) := rfl

@[simp, grind =]
lemma isFitted_iff {S : Sublocale L} : S.IsFitted ↔ S = S.fitting := Iff.rfl

/-- Every sublocale is contained in its fitting. -/
theorem le_fitting (S : Sublocale L) : S ≤ S.fitting :=
  le_sInf fun _ hU ↦ hU.2

/-- Sublocale fitting `Sublocale.fitting` is monotone on `Sublocale L`. -/
theorem fitting_mono : Monotone (fitting (L := L)) :=
  fun _ _ hST ↦ le_sInf fun _ ⟨hU, hTU⟩ ↦ sInf_le ⟨hU, hST.trans hTU⟩

/-- `S.fitting` is the least open-sublocale hull above `S`: for every `a : L`,
`S.fitting ≤ openSublocale a ↔ S ≤ openSublocale a`. -/
theorem fitting_le_openSublocale_iff {S : Sublocale L} {a : L} :
    S.fitting ≤ openSublocale a ↔ S ≤ openSublocale a :=
  ⟨S.le_fitting.trans, fun h ↦ sInf_le ⟨⟨a, rfl⟩, h⟩⟩

/-- A sublocale `S` is fitted if and only if `S` is an intersection of open sublocales. -/
theorem isFitted_iff_exists_sInf_openSublocale {S : Sublocale L} :
    S.IsFitted ↔ ∃ A : Set L, S = sInf (openSublocale '' A) where
  mp hS := by
    refine ⟨{a : L | S ≤ openSublocale a}, hS.trans (congrArg sInf ?_)⟩
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨⟨a, hU⟩, ha⟩ ↦ ⟨a, hU ▸ ha, hU.symm⟩,
      fun ⟨a, ha, hU⟩ ↦ ⟨⟨a, hU.symm⟩, hU ▸ ha⟩⟩
  mpr := by
    rintro ⟨A, hA⟩
    refine le_antisymm S.le_fitting ?_
    rw [hA]
    refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    exact fitting_le_openSublocale_iff.mpr (hA ▸ sInf_le (Set.mem_image_of_mem openSublocale ha))

/-- Every open sublocale `Sublocale.openSublocale a` is fitted. -/
theorem isFitted_openSublocale (a : L) : (openSublocale a).IsFitted :=
  le_antisymm (openSublocale a).le_fitting (fitting_le_openSublocale_iff.mpr le_rfl)

/-- Any intersection of fitted sublocales in `Sublocale L` is fitted. -/
theorem isFitted_sInf {𝒜 : Set (Sublocale L)} (h : ∀ S ∈ 𝒜, S.IsFitted) :
    (sInf 𝒜).IsFitted :=
  le_antisymm (sInf 𝒜).le_fitting
    (le_sInf fun S hS ↦ (fitting_mono (sInf_le hS)).trans_eq (h S hS).symm)

/-- Dot-notation alias: any intersection of fitted sublocales in `Sublocale L` is fitted. -/
theorem IsFitted.sInf {𝒜 : Set (Sublocale L)} (h : ∀ S ∈ 𝒜, S.IsFitted) :
    (sInf 𝒜).IsFitted :=
  isFitted_sInf h

/-- Any indexed intersection of fitted sublocales in `Sublocale L` is fitted. -/
theorem IsFitted.iInf {ι : Sort*} {f : ι → Sublocale L} (h : ∀ i, (f i).IsFitted) :
    (⨅ i, f i).IsFitted :=
  isFitted_sInf (Set.forall_mem_range.mpr h)

/-- For every sublocale `S`, its fitting `S.fitting` is fitted. -/
theorem isFitted_fitting (S : Sublocale L) : S.fitting.IsFitted :=
  isFitted_sInf fun _ ⟨⟨a, hU⟩, _⟩ ↦ hU ▸ isFitted_openSublocale a

/-- `Sublocale.fitting` is idempotent. -/
@[simp]
theorem fitting_idem (S : Sublocale L) : S.fitting.fitting = S.fitting :=
  (isFitted_fitting S).symm

/-- `S.fitting` is the least fitted sublocale containing `S`. -/
theorem fitting_le_of_isFitted {S T : Sublocale L} (hST : S ≤ T) (hT : T.IsFitted) :
    S.fitting ≤ T :=
  (fitting_mono hST).trans_eq hT.symm

end ClosureAndFitting

end Sublocale

/-! ### Dense and nearly open frame homomorphisms and sublocale points -/

namespace FrameHom

section DenseAndNearlyOpen

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- A frame homomorphism `f : FrameHom L M` is dense if `f a = ⊥` implies `a = ⊥`. -/
def IsDense (f : FrameHom L M) : Prop := ∀ ⦃a : L⦄, f a = ⊥ → a = ⊥

/-- Unfolding equation for `FrameHom.IsDense`. -/
lemma isDense_def (f : FrameHom L M) : f.IsDense = (∀ ⦃a : L⦄, f a = ⊥ → a = ⊥) := rfl

@[simp, grind =]
lemma isDense_iff {f : FrameHom L M} : f.IsDense ↔ ∀ ⦃a : L⦄, f a = ⊥ → a = ⊥ := Iff.rfl

/-- A frame homomorphism `f : FrameHom L M` is nearly open if it preserves pseudocomplements:
`f (aᶜ) = (f a)ᶜ` for all `a : L`. -/
def IsNearlyOpen (f : FrameHom L M) : Prop := ∀ a : L, f (aᶜ) = (f a)ᶜ

/-- Unfolding equation for `FrameHom.IsNearlyOpen`. -/
lemma isNearlyOpen_def (f : FrameHom L M) : f.IsNearlyOpen = (∀ a : L, f (aᶜ) = (f a)ᶜ) := rfl

@[simp, grind =]
lemma isNearlyOpen_iff {f : FrameHom L M} :
    f.IsNearlyOpen ↔ ∀ a : L, f (aᶜ) = (f a)ᶜ := Iff.rfl

/-- Every dense surjective frame homomorphism `f : FrameHom L M` is nearly open. -/
theorem IsDense.isNearlyOpen_of_surjective {f : FrameHom L M} (hd : f.IsDense)
    (hsurj : Function.Surjective f) : f.IsNearlyOpen := by
  intro a
  refine le_antisymm ?_ ?_
  · rw [le_compl_iff_disjoint_left, disjoint_iff, ← map_inf, inf_compl_eq_bot, map_bot]
  · obtain ⟨b, hb⟩ := hsurj ((f a)ᶜ)
    have hab : a ⊓ b = ⊥ := hd (by rw [map_inf, hb, inf_compl_eq_bot])
    have hle : b ≤ aᶜ := le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (inf_comm a b ▸ hab))
    exact hb ▸ OrderHomClass.mono f hle

end DenseAndNearlyOpen

end FrameHom

namespace Sublocale

section SublocalePointsAndRestriction

variable {L : Type*} [Order.Frame L]

/-- The restriction frame homomorphism `S.restrict : FrameHom L S` is dense if and only if the
sublocale `S` is dense. -/
theorem isDense_restrict_iff {S : Sublocale L} : S.restrict.IsDense ↔ S.IsDense := by
  rw [FrameHom.isDense_iff, ← isDense_toNucleus_iff, Nucleus.isDense_iff]
  refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
  · apply h
    rw [← coe_bot_carrier]
    exact S.restrict_of_mem (⊥ : S).property
  · have hval : (S.restrict a : L) = ⊥ := by
      rw [ha, coe_bot_carrier, h]
    exact le_bot_iff.mp ((S.toNucleus.le_apply (x := a)).trans_eq (by rw [toNucleus_apply, hval]))

/-- For any dense sublocale `S : Sublocale L`, the restriction surjection `S.restrict` is nearly
open. -/
theorem IsDense.isNearlyOpen_restrict {S : Sublocale L} (hS : S.IsDense) :
    S.restrict.IsNearlyOpen :=
  (isDense_restrict_iff.mpr hS).isNearlyOpen_of_surjective fun s ↦ ⟨s.val, S.restrict_of_mem
      s.property⟩

/-- An element `q : S` of a sublocale `S` is meet-prime in `S` if and only if `(q : L)` is
meet-prime in `L`. -/
theorem infPrime_coe_iff {S : Sublocale L} {q : S} :
    InfPrime (q : L) ↔ InfPrime q where
  mp hq := by
    refine ⟨fun hmax ↦ hq.ne_top ?_, fun x y hxy ↦ hq.inf_le.mp hxy⟩
    exact congrArg Subtype.val hmax.eq_top
  mpr hq := by
    refine ⟨fun hmax ↦ hq.ne_top ?_, fun a b hab ↦ ?_⟩
    · ext
      exact hmax.eq_top
    · have hres : S.restrict a ⊓ S.restrict b ≤ q := by
        rw [← map_inf]
        exact (OrderHomClass.mono S.restrict hab).trans_eq (S.restrict_of_mem q.property)
      rcases hq.inf_le.mp hres with ha | hb
      · exact Or.inl ((S.toNucleus.le_apply (x := a)).trans ha)
      · exact Or.inr ((S.toNucleus.le_apply (x := b)).trans hb)

/-- For a sublocale `S : Sublocale L` and a point `ξ : Locale.PT S`, the meet-prime kernel element
of `ξ.comp S.restrict : Locale.PT L` in `L` coincides with `(ξ.primeElement : L)`. -/
theorem primeElement_comp_restrict (S : Sublocale L) (ξ : Locale.PT S) :
    Locale.PT.primeElement (ξ.comp S.restrict) = (ξ.primeElement : L) := by
  refine le_antisymm ?_ ?_
  · rw [Locale.PT.primeElement_def]
    refine sSup_le fun a ha ↦ ?_
    have hnot : ¬ ξ (S.restrict a) := ha
    exact (S.toNucleus.le_apply (x := a)).trans
      (Subtype.coe_le_coe.mpr (Locale.PT.le_primeElement_iff.mpr hnot))
  · rw [Locale.PT.le_primeElement_iff]
    change ¬ ξ (S.restrict (ξ.primeElement : L))
    rw [S.restrict_of_mem ξ.primeElement.property]
    exact ξ.not_apply_primeElement

/-- Order isomorphism between localic points `Locale.PT S` of a sublocale `S : Sublocale L` and the
order dual of meet-prime elements of `L` belonging to `S`, `{p : L // InfPrime p ∧ p ∈ S}ᵒᵈ`. -/
def ptOrderIsoPrimeMem (S : Sublocale L) :
    Locale.PT S ≃o {p : L // InfPrime p ∧ p ∈ S}ᵒᵈ where
  toFun ξ :=
    OrderDual.toDual ⟨(ξ.primeElement : L), infPrime_coe_iff.mpr ξ.primeElement_infPrime,
      ξ.primeElement.property⟩
  invFun p :=
    Locale.PT.ofInfPrime
      ((@infPrime_coe_iff L _ S ⟨(OrderDual.ofDual p).val, (OrderDual.ofDual p).property.2⟩).mp
        (OrderDual.ofDual p).property.1)
  left_inv ξ := ξ.ofInfPrime_primeElement
  right_inv p := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    simp
  map_rel_iff' {ξ₁ ξ₂} := by
    change OrderDual.toDual (⟨(ξ₁.primeElement : L),
        infPrime_coe_iff.mpr ξ₁.primeElement_infPrime, ξ₁.primeElement.property⟩ :
        {p : L // InfPrime p ∧ p ∈ S}) ≤
      OrderDual.toDual ⟨(ξ₂.primeElement : L),
        infPrime_coe_iff.mpr ξ₂.primeElement_infPrime, ξ₂.primeElement.property⟩ ↔ ξ₁ ≤ ξ₂
    rw [OrderDual.toDual_le_toDual]
    exact (Subtype.coe_le_coe (x := ξ₂.primeElement) (y := ξ₁.primeElement)).trans
      Locale.PT.le_iff_primeElement_ge.symm

/-- Unfolding equation for `Sublocale.ptOrderIsoPrimeMem`. -/
lemma ptOrderIsoPrimeMem_def (S : Sublocale L) :
    ⇑(ptOrderIsoPrimeMem S) = fun ξ : Locale.PT S ↦
      OrderDual.toDual ⟨(ξ.primeElement : L), infPrime_coe_iff.mpr ξ.primeElement_infPrime,
        ξ.primeElement.property⟩ := rfl

@[simp]
lemma ptOrderIsoPrimeMem_apply (S : Sublocale L) (ξ : Locale.PT S) :
    (OrderDual.ofDual (S.ptOrderIsoPrimeMem ξ)).val = (ξ.primeElement : L) := rfl

@[simp]
lemma ptOrderIsoPrimeMem_symm_apply_apply (S : Sublocale L)
    (p : {p : L // InfPrime p ∧ p ∈ S}ᵒᵈ) (s : S) :
    S.ptOrderIsoPrimeMem.symm p s ↔ ¬ (s : L) ≤ (OrderDual.ofDual p).val := Iff.rfl

/-- A sublocale `S : Sublocale L` has no localic points (`IsEmpty (Locale.PT S)`) if and only if
`S` contains no meet-prime element of `L`. -/
theorem isEmpty_pt_iff {S : Sublocale L} :
    IsEmpty (Locale.PT S) ↔ ∀ p : L, InfPrime p → p ∉ S := by
  rw [S.ptOrderIsoPrimeMem.toEquiv.isEmpty_congr, OrderDual.ofDual.isEmpty_congr, isEmpty_subtype]
  exact forall_congr' fun _ ↦ not_and

end SublocalePointsAndRestriction

/-! ### Isolated localic points and topological perfection bridge -/

section CodensePrime

variable {L : Type*} [Order.Frame L]

/-- For every meet-prime element `p : L`, the codense sublocale `Sublocale.codenseSublocale p` has
two-element carrier `{⊤, p}`. -/
theorem coe_codenseSublocale_of_infPrime {p : L} (hp : InfPrime p) :
    ((codenseSublocale p : Sublocale L) : Set L) = {⊤, p} := by
  ext x
  rw [SetLike.mem_coe, mem_codenseSublocale_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hxp : x ≤ p
    · rw [himp_eq_top_iff.mpr hxp, top_himp] at hx
      exact Or.inr hx.symm
    · have hxp' : x ⇨ p ≤ p := (hp.inf_le.mp inf_himp_le).resolve_left hxp
      rw [himp_eq_top_iff.mpr hxp'] at hx
      exact Or.inl hx.symm
  · rintro (rfl | rfl) <;> simp

/-- An element `p : L` with `p ≠ ⊤` is meet-prime if and only if the codense sublocale
`Sublocale.codenseSublocale p` has carrier `{⊤, p}`. -/
theorem infPrime_iff_coe_codenseSublocale {p : L} (hp : p ≠ ⊤) :
    InfPrime p ↔ ((codenseSublocale p : Sublocale L) : Set L) = {⊤, p} where
  mp := coe_codenseSublocale_of_infPrime
  mpr hset := by
    refine ⟨fun hmax ↦ hp hmax.eq_top, fun a b hab ↦ or_iff_not_imp_left.mpr fun ha ↦ ?_⟩
    have hmem : (a ⇨ p) ⇨ p ∈ ((codenseSublocale p : Sublocale L) : Set L) := by
      rw [SetLike.mem_coe, mem_codenseSublocale_iff]
      exact (Nucleus.codenseNucleus p).idempotent a
    rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with htop | heq
    · have hap : a ⇨ p ≤ p := himp_eq_top_iff.mp htop
      exact (le_himp_iff.mpr (inf_comm a b ▸ hab)).trans hap
    · exact absurd (heq ▸ (Nucleus.codenseNucleus p).le_apply) ha

/-- A meet-prime element `p : L` belongs to the open sublocale `Sublocale.openSublocale a` if and
only if `¬ a ≤ p`. -/
theorem infPrime_mem_openSublocale_iff {p a : L} (hp : InfPrime p) :
    p ∈ openSublocale a ↔ ¬ a ≤ p := by
  rw [mem_openSublocale_iff]
  refine ⟨fun h hap ↦ hp.ne_top (h.symm.trans (himp_eq_top_iff.mpr hap)), fun hap ↦ ?_⟩
  exact le_antisymm ((hp.inf_le.mp inf_himp_le).resolve_left hap) le_himp

end CodensePrime

end Sublocale

namespace Order

/-- An element `p : L` of a frame `L` is an isolated localic point if `p` is meet-prime and its
codense sublocale `Sublocale.codenseSublocale p` is an open sublocale `Sublocale.openSublocale u`.
-/
def IsIsolatedPoint {L : Type*} [Order.Frame L] (p : L) : Prop :=
  InfPrime p ∧ ∃ u : L, Sublocale.codenseSublocale p = Sublocale.openSublocale u

/-- Unfolding equation for `Order.IsIsolatedPoint`. -/
lemma isIsolatedPoint_def {L : Type*} [Order.Frame L] (p : L) :
    IsIsolatedPoint p =
      (InfPrime p ∧ ∃ u : L, Sublocale.codenseSublocale p = Sublocale.openSublocale u) := rfl

@[simp, grind =]
lemma isIsolatedPoint_iff {L : Type*} [Order.Frame L] {p : L} :
    IsIsolatedPoint p ↔
      InfPrime p ∧ ∃ u : L, Sublocale.codenseSublocale p = Sublocale.openSublocale u := Iff.rfl

/-- A frame `L` has no isolated points if no element of `L` is an isolated localic point. -/
class HasNoIsolatedPoints (L : Type*) [Order.Frame L] : Prop where
  /-- No element of `L` satisfies `Order.IsIsolatedPoint`. -/
  not_isIsolatedPoint : ∀ p : L, ¬ IsIsolatedPoint p

section IsolatedPoints

variable {L : Type*} [Order.Frame L]

/-- Characterization of `Order.HasNoIsolatedPoints L`. -/
@[grind =]
theorem hasNoIsolatedPoints_iff :
    HasNoIsolatedPoints L ↔ ∀ p : L, ¬ IsIsolatedPoint p :=
  ⟨fun h ↦ h.not_isIsolatedPoint, fun h ↦ ⟨h⟩⟩

/-- Every pointless frame (`IsEmpty (Locale.PT L)`) has no isolated localic points. -/
instance instHasNoIsolatedPointsOfIsEmptyPT [IsEmpty (Locale.PT L)] :
    HasNoIsolatedPoints L where
  not_isIsolatedPoint _ hp := isEmptyElim (Locale.PT.ofInfPrime hp.1)

end IsolatedPoints

end Order

namespace Locale.PT

section Isolated

variable {L : Type*} [Order.Frame L]

/-- A localic point `ξ : Locale.PT L` is isolated if its meet-prime kernel element
`ξ.primeElement` satisfies `Order.IsIsolatedPoint`. -/
def IsIsolated (ξ : PT L) : Prop := Order.IsIsolatedPoint ξ.primeElement

/-- Unfolding equation for `Locale.PT.IsIsolated`. -/
lemma isIsolated_def (ξ : PT L) : ξ.IsIsolated = Order.IsIsolatedPoint ξ.primeElement := rfl

@[simp, grind =]
lemma isIsolated_iff {ξ : PT L} : ξ.IsIsolated ↔ Order.IsIsolatedPoint ξ.primeElement := Iff.rfl

end Isolated

end Locale.PT

namespace TopologicalSpace.Opens

section IsolatedAndPerfect

private lemma perfectSpace_iff_forall_not_isOpen_singleton {X : Type*} [TopologicalSpace X] :
    PerfectSpace X ↔ ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  rw [perfectSpace_def, preperfect_iff_nhds]
  refine ⟨fun h x hx ↦ ?_, fun h x _ U hU ↦ ?_⟩
  · obtain ⟨y, ⟨hy, _⟩, hyx⟩ := h x (Set.mem_univ x) {x} (hx.mem_nhds (Set.mem_singleton x))
    exact hyx (Set.mem_singleton_iff.mp hy)
  · obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.mp hU
    by_contra! hall
    have hW_eq : W = {x} :=
      Set.Subset.antisymm (fun y hy ↦ hall y ⟨hWU hy, Set.mem_univ y⟩)
        (Set.singleton_subset_iff.mpr hxW)
    exact h x (hW_eq ▸ hW)

/-- For any topological space `X` and point `x : X` such that `{x}` is open, the prime element of
`Locale.localePointOfSpacePoint X x` is an isolated point of `TopologicalSpace.Opens X`. -/
theorem isIsolatedPoint_primeElement_of_isOpen_singleton {X : Type*} [TopologicalSpace X] {x : X}
    (hx : IsOpen ({x} : Set X)) :
    Order.IsIsolatedPoint (Locale.localePointOfSpacePoint X x).primeElement := by
  let ξ := Locale.localePointOfSpacePoint X x
  let p := ξ.primeElement
  let W : Opens X := ⟨{x}, hx⟩
  refine ⟨ξ.primeElement_infPrime, W, ?_⟩
  have hWp : ∀ U : Opens X, x ∉ U → W ⇨ U = p := fun U hxU ↦ by
    refine le_antisymm ?_ ?_
    · rw [Locale.PT.le_primeElement_iff]
      intro hWU
      have hxW : x ∈ (W ⊓ (W ⇨ U) : Opens X) := ⟨rfl, hWU⟩
      exact hxU ((inf_himp_le : W ⊓ (W ⇨ U) ≤ U) hxW)
    · rw [le_himp_iff]
      rintro y ⟨hyp, hyW⟩
      rcases Set.mem_singleton_iff.mp hyW with rfl
      have hnot : ¬ ξ p := ξ.not_apply_primeElement
      exact False.elim (hnot hyp)
  ext U
  have hcod : ((Sublocale.codenseSublocale p : Sublocale (Opens X)) : Set (Opens X)) = {⊤, p} :=
    Sublocale.coe_codenseSublocale_of_infPrime ξ.primeElement_infPrime
  rw [← SetLike.mem_coe, hcod, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sublocale.mem_openSublocale_iff]
  refine ⟨?_, fun hU ↦ ?_⟩
  · rintro (rfl | rfl)
    · exact himp_top
    · exact hWp p ξ.not_apply_primeElement
  · by_cases hxU : x ∈ U
    · have hle : W ≤ U := Set.singleton_subset_iff.mpr hxU
      exact Or.inl (hU.symm.trans (himp_eq_top_iff.mpr hle))
    · exact Or.inr (hU.symm.trans (hWp U hxU))

/-- For a `T₀` topological space `X`, the open-set frame `TopologicalSpace.Opens X` has no isolated
points if and only if `X` is a perfect space (`PerfectSpace X`). -/
theorem hasNoIsolatedPoints_iff_perfectSpace {X : Type*} [TopologicalSpace X] [T0Space X] :
    Order.HasNoIsolatedPoints (Opens X) ↔ PerfectSpace X := by
  rw [Order.hasNoIsolatedPoints_iff, perfectSpace_iff_forall_not_isOpen_singleton]
  refine ⟨fun h x hx ↦ h _ (isIsolatedPoint_primeElement_of_isOpen_singleton hx), fun h p hp ↦ ?_⟩
  obtain ⟨hprime, W, hW_eq⟩ := hp
  have hcod : ((Sublocale.codenseSublocale p : Sublocale (Opens X)) : Set (Opens X)) = {⊤, p} :=
    Sublocale.coe_codenseSublocale_of_infPrime hprime
  have hp_mem : p ∈ Sublocale.openSublocale W := by
    rw [← hW_eq, ← SetLike.mem_coe, hcod]
    exact Or.inr rfl
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, Sublocale.mem_openSublocale_iff, bot_himp] at hp_mem
    exact hprime.ne_top hp_mem.symm
  have hW_nonempty : (W : Set X).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    exact hW_ne_bot (Opens.ext hemp)
  obtain ⟨x, hxW⟩ := hW_nonempty
  have hW_not_sub : ¬ (W : Set X) ⊆ {x} := fun hsub ↦
    h x ((Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hxW)) ▸ W.isOpen)
  obtain ⟨y, hyW, hyx⟩ := Set.not_subset.mp hW_not_sub
  have hnot_insep : ¬ Inseparable y x := fun hinsep ↦ hyx hinsep.eq
  rw [inseparable_iff_forall_isOpen] at hnot_insep
  push Not at hnot_insep
  obtain ⟨A, hA, hsep⟩ := hnot_insep
  let V : Opens X := W ⊓ ⟨A, hA⟩
  have hV_pos : ⊥ < V := by
    rw [bot_lt_iff_ne_bot]
    intro hV_bot
    have hemp : (V : Set X) = ∅ := congrArg SetLike.coe hV_bot
    rcases hsep with ⟨hyA, _⟩ | ⟨_, hxA⟩
    · exact Set.notMem_empty y (hemp ▸ ⟨hyW, hyA⟩)
    · exact Set.notMem_empty x (hemp ▸ ⟨hxW, hxA⟩)
  have hV_lt_W : V < W := by
    refine lt_of_le_of_ne inf_le_left fun hVW ↦ ?_
    have hcoe : (V : Set X) = (W : Set X) := congrArg SetLike.coe hVW
    rcases hsep with ⟨_, hxnotA⟩ | ⟨hynotA, _⟩
    · have hxV : x ∈ (V : Set X) := hcoe ▸ hxW
      exact hxnotA hxV.2
    · have hyV : y ∈ (V : Set X) := hcoe ▸ hyW
      exact hynotA hyV.2
  let e := Sublocale.openSublocaleOrderIsoIic W
  let s₀ := e.symm ⟨⊥, Set.mem_Iic.mpr bot_le⟩
  let s₁ := e.symm ⟨V, Set.mem_Iic.mpr inf_le_left⟩
  let s₂ := e.symm ⟨W, Set.mem_Iic.mpr le_rfl⟩
  have hs₀₁ : (s₀ : Opens X) < (s₁ : Opens X) :=
    Subtype.coe_lt_coe.mpr (e.symm.strictMono hV_pos)
  have hs₁₂ : (s₁ : Opens X) < (s₂ : Opens X) :=
    Subtype.coe_lt_coe.mpr (e.symm.strictMono hV_lt_W)
  have hmem₀ : (s₀ : Opens X) ∈ ({⊤, p} : Set (Opens X)) := by
    rw [← hcod, SetLike.mem_coe, hW_eq]; exact s₀.property
  have hmem₁ : (s₁ : Opens X) ∈ ({⊤, p} : Set (Opens X)) := by
    rw [← hcod, SetLike.mem_coe, hW_eq]; exact s₁.property
  have hs₀_eq : (s₀ : Opens X) = p :=
    (Set.mem_insert_iff.mp hmem₀).resolve_left (hs₀₁.trans_le le_top).ne
  have hs₁_eq : (s₁ : Opens X) = p :=
    (Set.mem_insert_iff.mp hmem₁).resolve_left (hs₁₂.trans_le le_top).ne
  exact hs₀₁.ne (hs₀_eq.trans hs₁_eq.symm)

/-- For any `T₀` perfect space `X`, the frame `TopologicalSpace.Opens X` has no isolated points. -/
instance instHasNoIsolatedPoints {X : Type*} [TopologicalSpace X] [T0Space X] [PerfectSpace X] :
    Order.HasNoIsolatedPoints (Opens X) :=
  hasNoIsolatedPoints_iff_perfectSpace.mpr inferInstance

end IsolatedAndPerfect

end TopologicalSpace.Opens

/-! ### Extremally disconnected frames and nontrivial witnesses -/

namespace Order

/-- A Heyting algebra (and in particular a frame) `L` is extremally disconnected (or De Morgan) if
it satisfies the second De Morgan law `(a ⊓ b)ᶜ = aᶜ ⊔ bᶜ` for all `a, b : L`. -/
class IsExtremallyDisconnectedFrame (L : Type*) [HeytingAlgebra L] : Prop where
  /-- Second De Morgan law for pseudocomplements. -/
  compl_inf_eq : ∀ a b : L, (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ

section ExtremallyDisconnectedHeyting

variable {L : Type*} [HeytingAlgebra L]

/-- Characterization of `Order.IsExtremallyDisconnectedFrame L` by `(a ⊓ b)ᶜ = aᶜ ⊔ bᶜ`. -/
@[grind =]
theorem isExtremallyDisconnectedFrame_iff :
    IsExtremallyDisconnectedFrame L ↔ ∀ a b : L, (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ :=
  ⟨fun h ↦ h.compl_inf_eq, fun h ↦ ⟨h⟩⟩

/-- A Heyting algebra `L` is extremally disconnected if and only if `aᶜ ⊔ aᶜᶜ = ⊤` for all
`a : L`. -/
theorem isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl :
    IsExtremallyDisconnectedFrame L ↔ ∀ a : L, aᶜ ⊔ aᶜᶜ = ⊤ where
  mp h a := by
    rw [← h.compl_inf_eq, inf_compl_eq_bot, compl_bot]
  mpr h := by
    refine ⟨fun a b ↦ le_antisymm ?_ (sup_le (compl_anti inf_le_left) (compl_anti inf_le_right))⟩
    set c : L := (a ⊓ b)ᶜ
    have hbc : b ⊓ c ≤ aᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      calc (b ⊓ c) ⊓ a
        _ = (a ⊓ b) ⊓ c := by ac_rfl
        _ = ⊥ := inf_compl_eq_bot
    have hacc : aᶜᶜ ⊓ c ≤ bᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      refine le_bot_iff.mp ?_
      calc (aᶜᶜ ⊓ c) ⊓ b
        _ = aᶜᶜ ⊓ (b ⊓ c) := by ac_rfl
        _ ≤ aᶜᶜ ⊓ aᶜ := inf_le_inf_left aᶜᶜ hbc
        _ = ⊥ := by rw [inf_comm, inf_compl_eq_bot]
    calc c
      _ = (aᶜ ⊔ aᶜᶜ) ⊓ c := by rw [h a, top_inf_eq]
      _ = aᶜ ⊓ c ⊔ aᶜᶜ ⊓ c := inf_sup_right aᶜ aᶜᶜ c
      _ ≤ aᶜ ⊔ bᶜ := sup_le_sup inf_le_left hacc

/-- In an extremally disconnected Heyting algebra `L`, `aᶜ ⊔ aᶜᶜ = ⊤` holds for every `a : L`. -/
theorem IsExtremallyDisconnectedFrame.compl_sup_compl_compl
    [IsExtremallyDisconnectedFrame L] (a : L) : aᶜ ⊔ aᶜᶜ = ⊤ :=
  isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl.mp inferInstance a

end ExtremallyDisconnectedHeyting

section ExtremallyDisconnectedFrame

variable {L : Type*} [Order.Frame L]

/-- A frame `L` is extremally disconnected if and only if for every `a : L`, the closure of the
open sublocale `Sublocale.openSublocale a` equals `Sublocale.openSublocale (aᶜᶜ)`. -/
theorem isExtremallyDisconnectedFrame_iff_closure_openSublocale_eq_compl_compl :
    IsExtremallyDisconnectedFrame L ↔
      ∀ a : L, (Sublocale.openSublocale a).closure = Sublocale.openSublocale (aᶜᶜ) := by
  rw [isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl]
  refine forall_congr' fun a ↦ ?_
  rw [Sublocale.closure_openSublocale]
  have hge : Sublocale.openSublocale (aᶜᶜ) ≤ Sublocale.closedSublocale (aᶜ) := by
    intro x hx
    rw [Sublocale.mem_openSublocale_iff] at hx
    rw [Sublocale.mem_closedSublocale_iff, ← hx, le_himp_iff, inf_compl_eq_bot]
    exact bot_le
  exact ⟨fun h ↦ le_antisymm (Sublocale.closedSublocale_le_openSublocale_iff.mpr h) hge,
    fun h ↦ Sublocale.closedSublocale_le_openSublocale_iff.mp h.le⟩

/-- A frame `L` is extremally disconnected if and only if the closure of every open sublocale of
`L` is an open sublocale. -/
theorem isExtremallyDisconnectedFrame_iff_forall_exists_closure_openSublocale_eq :
    IsExtremallyDisconnectedFrame L ↔
      ∀ a : L, ∃ b : L, (Sublocale.openSublocale a).closure = Sublocale.openSublocale b where
  mp h a :=
    ⟨aᶜᶜ, isExtremallyDisconnectedFrame_iff_closure_openSublocale_eq_compl_compl.mp h a⟩
  mpr h := by
    rw [isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl]
    intro a
    obtain ⟨b, hb⟩ := h a
    rw [Sublocale.closure_openSublocale] at hb
    have hab : aᶜ ⊔ b = ⊤ := Sublocale.closedSublocale_le_openSublocale_iff.mp hb.le
    have hbc_mem : bᶜ ∈ Sublocale.openSublocale b := by
      rw [Sublocale.mem_openSublocale_iff, ← himp_bot, himp_himp, inf_idem]
    have hac_le_bc : aᶜ ≤ bᶜ := Sublocale.mem_closedSublocale_iff.mp (hb ▸ hbc_mem)
    have hb_le_acc : b ≤ aᶜᶜ := le_compl_compl.trans (compl_anti hac_le_bc)
    exact top_unique (hab ▸ sup_le_sup_left hb_le_acc (aᶜ))

/-- Every complete Boolean algebra is an extremally disconnected frame. -/
instance instIsExtremallyDisconnectedFrameOfCompleteBooleanAlgebra
    {B : Type*} [CompleteBooleanAlgebra B] : IsExtremallyDisconnectedFrame B where
  compl_inf_eq _ _ := compl_inf

end ExtremallyDisconnectedFrame

end Order

namespace TopologicalSpace.Opens

section ExtremallyDisconnectedSpace

/-- For any topological space `X`, the open-set frame `TopologicalSpace.Opens X` is extremally
disconnected if and only if `X` is an extremally disconnected topological space. -/
theorem isExtremallyDisconnectedFrame_iff {X : Type*} [TopologicalSpace X] :
    Order.IsExtremallyDisconnectedFrame (Opens X) ↔ ExtremallyDisconnected X := by
  rw [Order.isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl]
  have hcoe : ∀ U : Opens X, ((Uᶜ ⊔ Uᶜᶜ : Opens X) : Set X) =
      (closure (U : Set X))ᶜ ∪ interior (closure (U : Set X)) := fun U ↦ by
    simp [coe_sup, coe_compl_eq_interior_compl, _root_.interior_compl]
  refine ⟨fun h ↦ ⟨fun A hA ↦ ?_⟩, fun h U ↦ ?_⟩
  · let U : Opens X := ⟨A, hA⟩
    have huniv : (closure A)ᶜ ∪ interior (closure A) = Set.univ := by
      have htop := congrArg SetLike.coe (h U)
      rwa [hcoe U, coe_top] at htop
    refine interior_eq_iff_isOpen.mp (Set.Subset.antisymm interior_subset fun x hx ↦ ?_)
    have hx_mem : x ∈ (closure A)ᶜ ∪ interior (closure A) := huniv ▸ Set.mem_univ x
    exact hx_mem.resolve_left (not_not_intro hx)
  · apply Opens.ext
    rw [hcoe U, coe_top, (h.open_closure (U : Set X) U.isOpen).interior_eq, Set.compl_union_self]

/-- For any extremally disconnected space `X`, `TopologicalSpace.Opens X` is an extremally
disconnected frame. -/
instance instIsExtremallyDisconnectedFrame
    {X : Type*} [TopologicalSpace X] [ExtremallyDisconnected X] :
    Order.IsExtremallyDisconnectedFrame (Opens X) :=
  isExtremallyDisconnectedFrame_iff.mpr inferInstance

end ExtremallyDisconnectedSpace

end TopologicalSpace.Opens

section Witnesses

/-- Non-Boolean positive `[Nontrivial]` witness: the three-element chain `Fin 3` is an extremally
disconnected frame. -/
instance Order.instIsExtremallyDisconnectedFrameFinThree :
    Order.IsExtremallyDisconnectedFrame (Fin 3) := by
  rw [Order.isExtremallyDisconnectedFrame_iff_compl_sup_compl_compl]
  intro a
  by_cases ha : a = ⊥
  · simp [ha]
  · have hac : aᶜ = ⊥ := (min_eq_bot.mp inf_compl_eq_bot).resolve_left ha
    simp [hac]

/-- Negative `[Nontrivial]` witness: `TopologicalSpace.Opens ℝ` is not an extremally disconnected
frame. -/
theorem TopologicalSpace.Opens.not_isExtremallyDisconnectedFrame_real :
    ¬ Order.IsExtremallyDisconnectedFrame (TopologicalSpace.Opens ℝ) := by
  rw [TopologicalSpace.Opens.isExtremallyDisconnectedFrame_iff]
  intro h
  have hopen : IsOpen (closure (Set.Ioo (0 : ℝ) 1)) := h.open_closure _ isOpen_Ioo
  rw [closure_Ioo (zero_ne_one' ℝ)] at hopen
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨l, u, ⟨hl0, h0u⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds h0)
  obtain ⟨x, hlx, hx0⟩ := exists_between hl0
  exact hx0.not_ge (hsub ⟨hlx, hx0.trans h0u⟩).1

/-- Negative `[Nontrivial]` witness: on `Fin 3`, the closed sublocale
`Sublocale.closedSublocale (1 : Fin 3)` is not fitted. -/
theorem Sublocale.not_isFitted_closedSublocale_one_fin_three :
    ¬ (Sublocale.closedSublocale (1 : Fin 3)).IsFitted := by
  rw [Sublocale.isFitted_iff]
  intro heq
  have h0_mem : (0 : Fin 3) ∈ (Sublocale.closedSublocale (1 : Fin 3)).fitting := by
    rw [Sublocale.fitting_def, Sublocale.mem_sInf]
    rintro _ ⟨⟨a, rfl⟩, hle⟩
    have hsup : (1 : Fin 3) ⊔ a = ⊤ := Sublocale.closedSublocale_le_openSublocale_iff.mp hle
    have ha_top : a = ⊤ := by
      match a with
      | 0 => exact absurd hsup (by decide)
      | 1 => exact absurd hsup (by decide)
      | 2 => rfl
    rw [ha_top, Sublocale.mem_openSublocale_iff, top_himp]
  rw [← heq, Sublocale.mem_closedSublocale_iff] at h0_mem
  exact absurd h0_mem (by decide)

/-- Positive `[Nontrivial]` witness: `TopologicalSpace.Opens ℝ` has no isolated localic points. -/
theorem TopologicalSpace.Opens.hasNoIsolatedPoints_real :
    Order.HasNoIsolatedPoints (TopologicalSpace.Opens ℝ) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: the two-element frame `Bool` does not satisfy
`Order.HasNoIsolatedPoints`. -/
theorem Order.not_hasNoIsolatedPoints_bool : ¬ Order.HasNoIsolatedPoints Bool := by
  rw [Order.hasNoIsolatedPoints_iff]
  push Not
  refine ⟨false, ?_⟩
  have hp : InfPrime (false : Bool) := by
    refine ⟨fun hmax ↦ Bool.false_ne_true hmax.eq_top, fun a b hab ↦ ?_⟩
    cases a <;> cases b <;> simp_all
  refine ⟨hp, true, ?_⟩
  have hcod : ((Sublocale.codenseSublocale false : Sublocale Bool) : Set Bool) = {⊤, false} :=
    Sublocale.coe_codenseSublocale_of_infPrime hp
  ext x
  rw [← SetLike.mem_coe, hcod, Sublocale.mem_openSublocale_iff]
  cases x <;> simp [himp_eq]

end Witnesses
