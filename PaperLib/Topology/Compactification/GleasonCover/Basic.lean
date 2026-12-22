module

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Topology.Baire.RegularOpen
public import PaperLib.Topology.Cardinal.IrreducibleMap
public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Topology.ExtremallyDisconnected

/-!
# Dense Complete Boolean Subalgebras, Extremally Disconnected Stone Spectra, and the Gleason Cover

This module develops the order-theoretic and topological foundations of Stonean spaces and the
Gleason cover:

1. **Dense complete Boolean subalgebras and extremally disconnected Stone spectra**: Koppelberg's
   surjectivity theorem for order-dense complete Boolean embeddings/subalgebras and Stone duality
   for extremally disconnected spaces.
2. **Regular open duality and the Gleason cover**: order duality with `RegularCloseds`, the Gleason
   cover `GleasonCover X := StoneSpectrum (RegularOpen X)`, the irreducible covering map
   `gleasonCoverMap`, functoriality and universal lifting along `IsIrreducibleMap`, rigidity on
   extremally disconnected spaces, and homeomorphism actions.

## Main declarations

- `OrderEmbedding.surjective_of_dense_of_isLUB`, `OrderEmbedding.orderIsoOfDenseComplete`,
  `BooleanAlgebra.surjective_of_injective_of_dense`, `BooleanSubalgebra.eq_top_of_dense_of_isLUB`,
  `BooleanSubalgebra.eq_top_of_dense_complete`, `BooleanAlgebra.eq_top_of_dense_complete`
- `StoneSpectrum.homeomorphOfOrderIso`, `StoneSpectrum.closure_eq_basicSet_sSup`,
  `StoneSpectrum.closure_iUnion_basicSet`, `StoneSpectrum.instExtremallyDisconnected`,
  `StoneSpectrum.extremallyDisconnected_iff_isLUB`
- `TopologicalSpace.RegularCloseds.orderIsoRegularOpen`, `TopologicalSpace.Clopens.toRegularOpen`,
  `TopologicalSpace.GleasonCover`, `TopologicalSpace.gleasonCoverMap`,
  `TopologicalSpace.isIrreducibleMap_gleasonCoverMap`,
  `TopologicalSpace.IsIrreducibleMap.regularOpenOrderIso`,
  `TopologicalSpace.IsIrreducibleMap.gleasonCoverHomeomorph`,
  `TopologicalSpace.IsIrreducibleMap.gleasonCoverLift`,
  `TopologicalSpace.gleasonCoverHomeomorphOfExtremallyDisconnected`,
  `TopologicalSpace.RegularOpen.mapHomeomorph`, `TopologicalSpace.GleasonCover.mapHomeomorph`
-/

@[expose] public section

open Filter Function Order Set Topology

/-! ### 1. Dense Complete Boolean Subalgebras and Extremally Disconnected Stone Spectra -/

section BooleanDenseComplete

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- If every subset of a Boolean algebra `A` admits a least upper bound in `A`, and `f : A ↪o B`
satisfies `f ⊥ = ⊥` with order-dense range, then `f` is surjective. -/
theorem OrderEmbedding.surjective_of_dense_of_isLUB (f : A ↪o B) (hf_bot : f ⊥ = ⊥)
    (hcomp : ∀ T : Set A, ∃ s : A, IsLUB T s)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ a : A, a ≠ ⊥ ∧ f a ≤ b) : Surjective f := by
  intro b
  obtain ⟨s, hs⟩ := hcomp {x : A | f x ≤ b}
  have hfs_le : f s ≤ b := by
    by_contra hnot
    obtain ⟨a₀, ha₀, hfa₀⟩ := hdense (f s \ b) (mt sdiff_eq_bot_iff.mp hnot)
    have ha₀_s : a₀ ≤ s := f.le_iff_le.mp (hfa₀.trans sdiff_le)
    have hs_compl : s ≤ a₀ᶜ := hs.2 fun x hx ↦ by
      have hdisj : f (a₀ ⊓ x) ≤ ⊥ :=
        (le_inf (f.monotone inf_le_left) (f.monotone inf_le_right)).trans
          ((inf_le_inf hfa₀ hx).trans (by simp))
      exact le_compl_iff_disjoint_left.mpr
        (disjoint_iff.mpr (f.injective ((le_bot_iff.mp hdisj).trans hf_bot.symm)))
    exact ha₀ (le_bot_iff.mp (by simpa using le_inf le_rfl (ha₀_s.trans hs_compl)))
  have hb_le : b ≤ f s := by
    by_contra hnot
    obtain ⟨a₁, ha₁, hfa₁⟩ := hdense (b \ f s) (mt sdiff_eq_bot_iff.mp hnot)
    have hbot : f a₁ ≤ ⊥ :=
      (le_inf hfa₁ (f.monotone (hs.1 (hfa₁.trans sdiff_le)))).trans (by simp)
    exact ha₁ (f.injective ((le_bot_iff.mp hbot).trans hf_bot.symm))
  exact ⟨s, le_antisymm hfs_le hb_le⟩

/-- Order isomorphism upgraded from an order-dense `OrderEmbedding` out of a
`CompleteBooleanAlgebra` preserving `⊥`. -/
noncomputable def OrderEmbedding.orderIsoOfDenseComplete {C : Type*} [CompleteBooleanAlgebra C]
    (f : C ↪o B) (hf_bot : f ⊥ = ⊥) (hdense : ∀ b : B, b ≠ ⊥ → ∃ a : C, a ≠ ⊥ ∧ f a ≤ b) :
    C ≃o B :=
  OrderIso.ofSurjective f
    (f.surjective_of_dense_of_isLUB hf_bot (fun T ↦ ⟨sSup T, isLUB_sSup T⟩) hdense)

/-- Any injective `BoundedLatticeHom` from a complete Boolean algebra `C` into a Boolean algebra
`B` with order-dense range is surjective. -/
theorem BooleanAlgebra.surjective_of_injective_of_dense {C : Type*} [CompleteBooleanAlgebra C]
    (f : BoundedLatticeHom C B) (hinj : Injective f)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ a : C, a ≠ ⊥ ∧ f a ≤ b) : Surjective f :=
  let emb : C ↪o B := ⟨⟨f, hinj⟩, by
    intro x y; change f x ≤ f y ↔ x ≤ y
    rw [← inf_eq_left, ← InfHomClass.map_inf f x y, hinj.eq_iff, inf_eq_left]⟩
  emb.surjective_of_dense_of_isLUB (map_bot f) (fun T ↦ ⟨sSup T, isLUB_sSup T⟩) hdense

/-- Any order-dense `BooleanSubalgebra` `S` of `B` in which every subset has a least upper bound
in `S` equals `⊤`. -/
theorem BooleanSubalgebra.eq_top_of_dense_of_isLUB (S : BooleanSubalgebra B)
    (hcomp : ∀ T : Set S, ∃ s : S, IsLUB T s)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ a ∈ S, a ≠ ⊥ ∧ a ≤ b) : S = ⊤ := by
  have hsurj : Surjective (OrderEmbedding.subtype (· ∈ S)) :=
    (OrderEmbedding.subtype (· ∈ S)).surjective_of_dense_of_isLUB S.val_bot hcomp fun b hb ↦ by
      obtain ⟨a, haS, ha0, hab⟩ := hdense b hb
      exact ⟨⟨a, haS⟩, fun h ↦ ha0 (congrArg Subtype.val h), hab⟩
  exact BooleanSubalgebra.ext fun b ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    obtain ⟨a, rfl⟩ := hsurj b; exact a.property⟩

/-- Any order-dense `BooleanSubalgebra` `S` of `B` with `SupSet S` computing least upper bounds in
the induced order equals `⊤`. -/
theorem BooleanSubalgebra.eq_top_of_dense_complete (S : BooleanSubalgebra B) [SupSet S]
    (hLUB : ∀ T : Set S, IsLUB T (sSup T))
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ a ∈ S, a ≠ ⊥ ∧ a ≤ b) : S = ⊤ :=
  S.eq_top_of_dense_of_isLUB (fun T ↦ ⟨sSup T, hLUB T⟩) hdense

/-- Subset formulation of Koppelberg's theorem: an order-dense subset `S : Set B` closed under
`⊥`, `⊔`, `⊓`, `ᶜ` and arbitrary suprema within `S` equals `Set.univ`. -/
theorem BooleanAlgebra.eq_top_of_dense_complete {S : Set B} (hbot : (⊥ : B) ∈ S)
    (hsup : ∀ ⦃x y : B⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S)
    (hinf : ∀ ⦃x y : B⦄, x ∈ S → y ∈ S → x ⊓ y ∈ S) (hcompl : ∀ ⦃x : B⦄, x ∈ S → xᶜ ∈ S)
    (hcomp : ∀ T : Set B, T ⊆ S → ∃ s ∈ S, (∀ t ∈ T, t ≤ s) ∧ ∀ u ∈ S, (∀ t ∈ T, t ≤ u) → s ≤ u)
    (hdense : ∀ b : B, b ≠ ⊥ → ∃ a ∈ S, a ≠ ⊥ ∧ a ≤ b) : S = Set.univ := by
  let L : BooleanSubalgebra B :=
    { carrier := S
      supClosed' := fun _ hx _ hy ↦ hsup hx hy
      infClosed' := fun _ hx _ hy ↦ hinf hx hy
      compl_mem' := fun hx ↦ hcompl hx
      bot_mem' := hbot }
  refine congrArg SetLike.coe (L.eq_top_of_dense_of_isLUB (fun T ↦ ?_) hdense)
  obtain ⟨s, hsS, hle, hmin⟩ := hcomp (Subtype.val '' T) (by rintro _ ⟨t, -, rfl⟩; exact t.property)
  exact ⟨⟨s, hsS⟩, fun t ht ↦ hle t.val ⟨t, ht, rfl⟩,
    fun u hu ↦ hmin u.val u.property (by rintro _ ⟨t, ht, rfl⟩; exact hu ht)⟩

end BooleanDenseComplete

namespace StoneSpectrum

section ExtremallyDisconnected

variable {A B : Type*}

/-- Contravariant homeomorphism `StoneSpectrum B ≃ₜ StoneSpectrum A` induced by an order
isomorphism `e : A ≃o B` of Boolean algebras. -/
def homeomorphOfOrderIso [BooleanAlgebra A] [BooleanAlgebra B] (e : A ≃o B) :
    StoneSpectrum B ≃ₜ StoneSpectrum A :=
  let f : BoundedLatticeHom A B := ⟨⟨⟨e, map_sup e⟩, map_inf e⟩, map_top e, map_bot e⟩
  let g : BoundedLatticeHom B A :=
    ⟨⟨⟨e.symm, map_sup e.symm⟩, map_inf e.symm⟩, map_top e.symm, map_bot e.symm⟩
  { toFun := comap f
    invFun := comap g
    left_inv p := by
      have hid : f.comp g = BoundedLatticeHom.id B := BoundedLatticeHom.ext e.apply_symm_apply
      simpa [hid] using ContinuousMap.congr_fun (comap_comp f g).symm p
    right_inv q := by
      have hid : g.comp f = BoundedLatticeHom.id A := BoundedLatticeHom.ext e.symm_apply_apply
      simpa [hid] using ContinuousMap.congr_fun (comap_comp g f).symm q
    continuous_toFun := (comap f).continuous
    continuous_invFun := (comap g).continuous }

@[simp, grind =] lemma mem_homeomorphOfOrderIso [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) {p : StoneSpectrum B} {a : A} :
    a ∈ homeomorphOfOrderIso e p ↔ e a ∈ p := Iff.rfl

@[simp, grind =] lemma mem_homeomorphOfOrderIso_symm [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) {q : StoneSpectrum A} {b : B} :
    b ∈ (homeomorphOfOrderIso e).symm q ↔ e.symm b ∈ q := Iff.rfl

private lemma closure_eq_basicSet_of_isLUB [BooleanAlgebra B] {W : Set (StoneSpectrum B)}
    (hW : IsOpen W) {s : B} (hs : IsLUB {a : B | basicSet a ⊆ W} s) :
    closure W = basicSet s := by
  refine Subset.antisymm (closure_minimal (fun p hp ↦ ?_) (isClosed_basicSet s)) (fun p hp ↦ ?_)
  · obtain ⟨_, ⟨a, rfl⟩, hpa, haW⟩ :=
      isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hp hW
    exact mem_basicSet.mpr (p.mem_of_le (hs.1 haW) (mem_basicSet.mp hpa))
  · rw [mem_closure_iff]; intro N hN hpN
    obtain ⟨_, ⟨b, rfl⟩, hpb, hbN⟩ :=
      isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hpN hN
    by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
    have hs_le : s ≤ bᶜ := hs.2 fun a haW ↦ by
      have hemp : basicSet (b ⊓ a) = basicSet ⊥ := by
        rw [basicSet_inf, basicSet_bot, ← subset_empty_iff, ← hdisj]
        exact inter_subset_inter hbN haW
      exact le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (basicSet_injective hemp))
    exact (compl_mem_iff.mp (p.mem_of_le hs_le (mem_basicSet.mp hp))) (mem_basicSet.mp hpb)

/-- On `StoneSpectrum B` for a complete Boolean algebra `B`, the closure of any open set `W` is
`basicSet (sSup {a : B | basicSet a ⊆ W})`. -/
theorem closure_eq_basicSet_sSup [CompleteBooleanAlgebra B] {W : Set (StoneSpectrum B)}
    (hW : IsOpen W) : closure W = basicSet (sSup {a : B | basicSet a ⊆ W}) :=
  closure_eq_basicSet_of_isLUB hW (isLUB_sSup _)

/-- Closure of an indexed union of basic clopen sets in `StoneSpectrum B` equals `basicSet` of the
supremum. -/
@[simp] theorem closure_iUnion_basicSet [CompleteBooleanAlgebra B] {ι : Sort*} (f : ι → B) :
    closure (⋃ i, basicSet (f i)) = basicSet (⨆ i, f i) := by
  rw [closure_eq_basicSet_sSup (isOpen_iUnion fun i ↦ isOpen_basicSet (f i))]
  exact congrArg basicSet (le_antisymm
    (sSup_le fun a ha ↦ basicSet_subset_iff.mp
      (ha.trans (iUnion_subset fun i ↦ basicSet_subset_iff.mpr (le_iSup f i))))
    (iSup_le fun i ↦ le_sSup (subset_iUnion (fun j ↦ basicSet (f j)) i)))

/-- The Stone spectrum of any complete Boolean algebra is extremally disconnected. -/
instance instExtremallyDisconnected [CompleteBooleanAlgebra B] :
    ExtremallyDisconnected (StoneSpectrum B) where
  open_closure _ hW := closure_eq_basicSet_sSup hW ▸ isOpen_basicSet _

/-- `StoneSpectrum B` is extremally disconnected if and only if every subset of `B` has a least
upper bound. -/
theorem extremallyDisconnected_iff_isLUB [BooleanAlgebra B] :
    ExtremallyDisconnected (StoneSpectrum B) ↔ ∀ S : Set B, ∃ c : B, IsLUB S c := by
  refine ⟨fun hed S ↦ ?_, fun hcomp ↦ ⟨fun W hW ↦ ?_⟩⟩
  · let W : Set (StoneSpectrum B) := ⋃ a ∈ S, basicSet a
    let K : TopologicalSpace.Clopens (StoneSpectrum B) :=
      ⟨closure W, isClosed_closure, hed.open_closure W (isOpen_biUnion fun a _ ↦ isOpen_basicSet a)⟩
    let c : B := (clopensOrderIso B).symm K
    have hc : basicSet c = closure W :=
      congrArg SetLike.coe (OrderIso.apply_symm_apply (clopensOrderIso B) K)
    exact ⟨c, fun a ha ↦ basicSet_subset_iff.mp (hc ▸ (subset_biUnion_of_mem ha).trans
      subset_closure), fun u hu ↦ basicSet_subset_iff.mp (hc ▸ closure_minimal
        (iUnion₂_subset fun a ha ↦ basicSet_subset_iff.mpr (hu ha)) (isClosed_basicSet u))⟩
  · obtain ⟨s, hs⟩ := hcomp {a : B | basicSet a ⊆ W}
    exact closure_eq_basicSet_of_isLUB hW hs ▸ isOpen_basicSet s

end ExtremallyDisconnected

end StoneSpectrum

/-! ### 2. Regular Open Duality and the Gleason Cover -/

namespace TopologicalSpace

section RegularOpenBridges

variable {X : Type*} [TopologicalSpace X]

@[simp] lemma RegularOpen.ofSet_empty : RegularOpen.ofSet (∅ : Set X) = ⊥ := by ext x; simp

@[simp] lemma RegularOpen.ofSet_univ : RegularOpen.ofSet (Set.univ : Set X) = ⊤ := by ext x; simp

/-- For any `s : Set X`, `closure (RegularOpen.ofSet s : Set X) ⊆ closure s`. -/
lemma RegularOpen.closure_ofSet_subset (s : Set X) :
    closure (RegularOpen.ofSet s : Set X) ⊆ closure s :=
  RegularOpen.coe_ofSet s ▸ closure_minimal interior_subset isClosed_closure

/-- Monotonicity of `RegularOpen.ofSet` under set inclusion. -/
lemma RegularOpen.ofSet_mono : Monotone (RegularOpen.ofSet (X := X)) :=
  fun _ _ h ↦ interior_mono (closure_mono h)

/-- On an empty space, `RegularOpen X` has a unique element. -/
instance RegularOpen.instUnique [IsEmpty X] : Unique (RegularOpen X) where
  uniq _ := RegularOpen.ext (Subsingleton.elim _ _)

/-- A bundled regular open subset is nonempty as a set if and only if it is not `⊥`. -/
lemma RegularOpen.coe_nonempty {U : RegularOpen X} : (U : Set X).Nonempty ↔ U ≠ ⊥ :=
  ne_empty_iff_nonempty.symm.trans (SetLike.coe_injective.eq_iff' RegularOpen.coe_bot).not

variable (X) in
/-- Order isomorphism `RegularCloseds X ≃o RegularOpen X` given by interior and closure. -/
def RegularCloseds.orderIsoRegularOpen : RegularCloseds X ≃o RegularOpen X where
  toFun F := ⟨interior (F : Set X), by rw [isRegularOpen_iff, F.isRegularClosed]⟩
  invFun U := ⟨closure (U : Set X), isRegularClosed_closure_of_isOpen U.isOpen⟩
  left_inv F := RegularCloseds.ext F.isRegularClosed
  right_inv U := RegularOpen.ext U.interior_closure_coe
  map_rel_iff' {F₁ F₂} := ⟨fun h ↦ by
      change (F₁ : Set X) ⊆ F₂
      rw [← F₁.isRegularClosed, ← F₂.isRegularClosed]; exact closure_mono h,
    fun h ↦ interior_mono h⟩

@[simp, grind =] lemma RegularCloseds.coe_orderIsoRegularOpen_apply (F : RegularCloseds X) :
    ((RegularCloseds.orderIsoRegularOpen X F : RegularOpen X) : Set X) = interior (F : Set X) := rfl

@[simp, grind =] lemma RegularCloseds.coe_orderIsoRegularOpen_symm_apply (U : RegularOpen X) :
    (((RegularCloseds.orderIsoRegularOpen X).symm U : RegularCloseds X) : Set X) =
      closure (U : Set X) := rfl

variable (X) in
/-- Canonical injective bounded lattice homomorphism embedding `Clopens X` into `RegularOpen X`. -/
def Clopens.toRegularOpen : BoundedLatticeHom (Clopens X) (RegularOpen X) where
  toFun C := ⟨(C : Set X), C.isClopen.isRegularOpen⟩
  map_sup' C₁ C₂ := RegularOpen.ext
    (isRegularOpen_iff.mp (C₁.isClopen.union C₂.isClopen).isRegularOpen).symm
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp, grind =] lemma Clopens.coe_toRegularOpen (C : Clopens X) :
    ((Clopens.toRegularOpen X C : RegularOpen X) : Set X) = (C : Set X) := rfl

/-- `Clopens.toRegularOpen X` is injective. -/
theorem Clopens.toRegularOpen_injective : Injective (Clopens.toRegularOpen X) :=
  fun _ _ h ↦ Clopens.ext (congrArg (fun U : RegularOpen X ↦ (U : Set X)) h)

end RegularOpenBridges

/-- The **Gleason cover** $\widehat{X} = \mathrm{Spec}_{\mathrm{B}}(\mathrm{RO}(X))$ of a
topological space `X`, realized as the Stone spectrum of `RegularOpen X`. -/
abbrev GleasonCover (X : Type*) [TopologicalSpace X] : Type _ := StoneSpectrum (RegularOpen X)

section GleasonCoverMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] in
private lemma closure_compl_ofSet_subset_compl {O : Set X} (hO : IsOpen O) :
    closure (((RegularOpen.ofSet O)ᶜ : RegularOpen X) : Set X) ⊆ Oᶜ := by
  refine closure_minimal ?_ hO.isClosed_compl
  rw [RegularOpen.coe_compl, RegularOpen.coe_ofSet]
  exact compl_subset_compl.mpr ((interior_maximal subset_closure hO).trans subset_closure)

/-- Every ultrafilter `p` on `RegularOpen X` for a compact Hausdorff space `X` has a unique point
in $\bigcap_{U \in p} \overline{U}$. -/
theorem existsUnique_mem_closure_gleasonCover (p : GleasonCover X) :
    ∃! x : X, ∀ U : RegularOpen X, U ∈ p → x ∈ closure (U : Set X) := by
  let ι := {U : RegularOpen X // U ∈ p}
  have hne_ι : Nonempty ι := ⟨⟨⊤, p.top_mem⟩⟩
  have hdir : Directed (· ≥ ·) (fun u : ι ↦ closure (u.val : Set X)) := fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ ↦
    ⟨⟨U₁ ⊓ U₂, p.toPFilter.inf_mem hU₁ hU₂⟩,
      closure_mono inter_subset_left, closure_mono inter_subset_right⟩
  have hne_cl : ∀ u : ι, (closure (u.val : Set X)).Nonempty := fun ⟨_, hU⟩ ↦
    (RegularOpen.coe_nonempty.mpr fun hbot ↦ p.bot_notMem (hbot ▸ hU)).closure
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun u : ι ↦ closure (u.val : Set X)) hdir hne_cl
    (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  refine ⟨x, fun U hU ↦ mem_iInter.mp hx ⟨U, hU⟩, fun y hy ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨O₁, O₂, hO₁, hO₂, hyO₁, hxO₂, hdisj⟩ := t2_separation hne
  rcases p.mem_or_compl_mem (RegularOpen.ofSet O₁) with hVp | hVcp
  · exact (hdisj.closure_left hO₂).notMem_of_mem_left
      (RegularOpen.closure_ofSet_subset O₁ (mem_iInter.mp hx ⟨_, hVp⟩)) hxO₂
  · exact closure_compl_ofSet_subset_compl hO₁ (hy _ hVcp) hyO₁

variable (X) in
/-- Canonical covering map $\pi_X : \widehat{X} \to X$ sending `p : GleasonCover X` to the unique
point in $\bigcap_{U \in p} \overline{U}$. -/
noncomputable def gleasonCoverMap (p : GleasonCover X) : X :=
  (existsUnique_mem_closure_gleasonCover p).choose

/-- Definitional unfolding of `TopologicalSpace.gleasonCoverMap`. -/
lemma gleasonCoverMap_def (p : GleasonCover X) :
    gleasonCoverMap X p = (existsUnique_mem_closure_gleasonCover p).choose := rfl

/-- For every `p : GleasonCover X` and `U ∈ p`, `gleasonCoverMap X p ∈ closure (U : Set X)`. -/
theorem gleasonCoverMap_mem_closure {p : GleasonCover X} {U : RegularOpen X} (hU : U ∈ p) :
    gleasonCoverMap X p ∈ closure (U : Set X) :=
  (existsUnique_mem_closure_gleasonCover p).choose_spec.1 U hU

/-- Unique characterization of `gleasonCoverMap X p` by membership in `closure U` for `U ∈ p`. -/
theorem gleasonCoverMap_eq_iff {p : GleasonCover X} {x : X} :
    gleasonCoverMap X p = x ↔ ∀ U : RegularOpen X, U ∈ p → x ∈ closure (U : Set X) :=
  ⟨fun h ↦ h ▸ fun _ hU ↦ gleasonCoverMap_mem_closure hU,
    fun hx ↦ ((existsUnique_mem_closure_gleasonCover p).choose_spec.2 x hx).symm⟩

/-- If `O` is open and `gleasonCoverMap X p ∈ O`, then `RegularOpen.ofSet O ∈ p`. -/
lemma mem_gleasonCover_ofSet_of_isOpen {p : GleasonCover X} {O : Set X} (hO : IsOpen O)
    (hx : gleasonCoverMap X p ∈ O) : RegularOpen.ofSet O ∈ p := by
  by_contra hnot
  exact closure_compl_ofSet_subset_compl hO
    (gleasonCoverMap_mem_closure ((p.mem_or_compl_mem _).resolve_left hnot)) hx

/-- The Gleason covering map `gleasonCoverMap X : GleasonCover X → X` is continuous. -/
theorem continuous_gleasonCoverMap : Continuous (gleasonCoverMap X) :=
  continuous_iff_continuousAt.mpr fun p _ hW ↦ by
    obtain ⟨F, hF_nhds, hF_closed, hFW⟩ := exists_mem_nhds_isClosed_subset hW
    let U : RegularOpen X := RegularOpen.ofSet (interior F)
    have hpU : p ∈ StoneSpectrum.basicSet U := StoneSpectrum.mem_basicSet.mpr
      (mem_gleasonCover_ofSet_of_isOpen isOpen_interior (mem_interior_iff_mem_nhds.mpr hF_nhds))
    exact Filter.mem_map.mpr (Filter.mem_of_superset
      ((StoneSpectrum.isOpen_basicSet U).mem_nhds hpU) fun _ hq ↦
      hFW (closure_minimal interior_subset hF_closed (RegularOpen.closure_ofSet_subset _
        (gleasonCoverMap_mem_closure (StoneSpectrum.mem_basicSet.mp hq)))))

/-- Image of `StoneSpectrum.basicSet U` under `gleasonCoverMap X` equals `closure (U : Set X)`. -/
@[simp] theorem image_gleasonCoverMap_basicSet (U : RegularOpen X) :
    gleasonCoverMap X '' StoneSpectrum.basicSet U = closure (U : Set X) := by
  refine Subset.antisymm ?_ (fun x hx ↦ ?_)
  · rintro _ ⟨p, hp, rfl⟩; exact gleasonCoverMap_mem_closure (StoneSpectrum.mem_basicSet.mp hp)
  · let F₀ : Order.PFilter (RegularOpen X) := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
      (F := {V : RegularOpen X | ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ RegularOpen.ofSet O ⊓ U ≤ V})
      ⟨⊤, Set.univ, isOpen_univ, trivial, le_top⟩
      (fun V₁ ⟨O₁, hO₁, hx₁, hle₁⟩ V₂ ⟨O₂, hO₂, hx₂, hle₂⟩ ↦
        ⟨V₁ ⊓ V₂, ⟨O₁ ∩ O₂, hO₁.inter hO₂, ⟨hx₁, hx₂⟩,
          (inf_le_inf_right U (le_inf (RegularOpen.ofSet_mono inter_subset_left)
            (RegularOpen.ofSet_mono inter_subset_right))).trans
            (by simpa [inf_assoc, inf_left_comm, inf_idem] using inf_le_inf hle₁ hle₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hle ⟨O, hO, hxO, hOU⟩ ↦ ⟨O, hO, hxO, hOU.trans hle⟩)
    have hdisj : Disjoint (F₀ : Set (RegularOpen X))
        (Order.Ideal.principal (⊥ : RegularOpen X) : Set (RegularOpen X)) := by
      rw [Set.disjoint_left]; rintro V ⟨O, hO, hxO, hle⟩ hbot
      obtain ⟨z, hzO, hzU⟩ := mem_closure_iff.mp hx O hO hxO
      have hz : z ∈ ((RegularOpen.ofSet O ⊓ U : RegularOpen X) : Set X) :=
        ⟨interior_maximal subset_closure hO hzO, hzU⟩
      rwa [le_bot_iff.mp (hle.trans (Order.Ideal.mem_principal.mp hbot)), RegularOpen.coe_bot] at hz
    obtain ⟨P, hP, hF₀P, -⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    let p : GleasonCover X := ⟨P, hP⟩
    refine ⟨p, StoneSpectrum.mem_basicSet.mpr (hF₀P ⟨Set.univ, isOpen_univ, trivial, by simp⟩),
      by_contra fun hne ↦ ?_⟩
    obtain ⟨O₁, O₂, hO₁, hO₂, hyO₁, hxO₂, hdisjO⟩ := t2_separation hne
    exact (hdisjO.closure_right hO₁).notMem_of_mem_left hyO₁ (RegularOpen.closure_ofSet_subset O₂
      (gleasonCoverMap_mem_closure (hF₀P ⟨O₂, hO₂, hxO₂, inf_le_left⟩)))

/-- `gleasonCoverMap X` is surjective for any compact Hausdorff space `X`. -/
theorem surjective_gleasonCoverMap : Surjective (gleasonCoverMap X) := by
  rw [← range_eq_univ, ← image_univ, ← StoneSpectrum.basicSet_top, image_gleasonCoverMap_basicSet,
    RegularOpen.coe_top, closure_univ]

/-- The small image of `StoneSpectrum.basicSet U` along `gleasonCoverMap X` is `(U : Set X)`. -/
@[simp] theorem smallImage_gleasonCoverMap_basicSet (U : RegularOpen X) :
    smallImage (gleasonCoverMap X) (StoneSpectrum.basicSet U) = (U : Set X) := by
  rw [smallImage_def, ← StoneSpectrum.basicSet_compl, image_gleasonCoverMap_basicSet,
    RegularOpen.coe_compl, closure_compl, compl_compl, U.interior_closure_coe]

/-- The Gleason covering map `gleasonCoverMap X` is an irreducible continuous surjection. -/
theorem isIrreducibleMap_gleasonCoverMap : IsIrreducibleMap (gleasonCoverMap X) := by
  refine ⟨continuous_gleasonCoverMap, surjective_gleasonCoverMap, fun F hF him ↦ ?_⟩
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_compl.mpr hne
  obtain ⟨_, ⟨U, rfl⟩, hpU, hUFc⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hp hF.isOpen_compl
  have huniv : (Set.univ : Set X) ⊆ closure ((Uᶜ : RegularOpen X) : Set X) := by
    rw [← him, ← image_gleasonCoverMap_basicSet]
    exact image_mono (StoneSpectrum.basicSet_compl U ▸ subset_compl_comm.mp hUFc)
  rw [RegularOpen.coe_compl, closure_compl, U.interior_closure_coe, univ_subset_iff,
    compl_univ_iff] at huniv
  exact (RegularOpen.coe_nonempty.mpr
    (fun hbot ↦ p.bot_notMem (hbot ▸ StoneSpectrum.mem_basicSet.mp hpU))).ne_empty huniv

/-- When a compact Hausdorff space `X` is extremally disconnected, `gleasonCoverMap X` upgrades to
a homeomorphism `GleasonCover X ≃ₜ X`. -/
noncomputable def gleasonCoverHomeomorphOfExtremallyDisconnected [ExtremallyDisconnected X] :
    GleasonCover X ≃ₜ X :=
  ExtremallyDisconnected.homeoCompactToT2 continuous_gleasonCoverMap surjective_gleasonCoverMap
    fun _ hE₀ hclosed him ↦
      hE₀ (isIrreducibleMap_gleasonCoverMap.eq_univ_of_isClosed_of_image_eq_univ hclosed him)

@[simp] lemma gleasonCoverHomeomorphOfExtremallyDisconnected_apply [ExtremallyDisconnected X]
    (p : GleasonCover X) :
    gleasonCoverHomeomorphOfExtremallyDisconnected p = gleasonCoverMap X p := rfl

end GleasonCoverMap

section IrreducibleFunctoriality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma closure_image_eq_closure_smallImage {π : Y → X}
    (hπ : IsIrreducibleMap π) {G : Set Y} (hG : IsOpen G) :
    closure (π '' G) = closure (smallImage π G) := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_mono fun x hx ↦ ?_)
  · rintro _ ⟨y, hyG, rfl⟩; rw [mem_closure_iff]; intro N hN hyN
    obtain ⟨z, hz⟩ := hπ.nonempty_smallImage (hG.inter (hN.preimage hπ.continuous)) ⟨y, hyG, hyN⟩
    obtain ⟨y', rfl⟩ := hπ.surjective z
    exact ⟨π y', (mem_smallImage_iff.mp hz y' rfl).2, smallImage_mono inter_subset_left hz⟩
  · obtain ⟨y, rfl⟩ := hπ.surjective x
    exact mem_image_of_mem π (mem_smallImage_iff.mp hx y rfl)

/-- Round-trip identity `ofSet (smallImage π (ofSet (π ⁻¹' U))) = U` for an irreducible map `π`. -/
theorem IsIrreducibleMap.ofSet_smallImage_ofSet_preimage {π : Y → X}
    (hπ : IsIrreducibleMap π) (U : RegularOpen X) :
    RegularOpen.ofSet (smallImage π (RegularOpen.ofSet (π ⁻¹' (U : Set X)) : Set Y)) = U := by
  apply RegularOpen.ext
  rw [RegularOpen.coe_ofSet, ← closure_image_eq_closure_smallImage hπ
    (RegularOpen.ofSet (π ⁻¹' (U : Set X))).isOpen]
  have h₁ : (U : Set X) ⊆ π '' (RegularOpen.ofSet (π ⁻¹' (U : Set X)) : Set Y) := by
    rw [RegularOpen.coe_ofSet]
    simpa only [hπ.surjective.image_preimage] using image_mono (f := π)
      (interior_maximal subset_closure (U.isOpen.preimage hπ.continuous))
  have h₂ : π '' (RegularOpen.ofSet (π ⁻¹' (U : Set X)) : Set Y) ⊆ closure (U : Set X) :=
    (image_mono interior_subset).trans ((image_closure_subset_closure_image hπ.continuous).trans
      (by rw [hπ.surjective.image_preimage]))
  rw [Subset.antisymm (closure_minimal h₂ isClosed_closure) (closure_mono h₁),
    U.interior_closure_coe]

/-- Round-trip identity `ofSet (π ⁻¹' (ofSet (smallImage π V))) = V` for an irreducible map `π`. -/
theorem IsIrreducibleMap.ofSet_preimage_ofSet_smallImage [CompactSpace Y] [T2Space X] {π : Y → X}
    (hπ : IsIrreducibleMap π) (V : RegularOpen Y) :
    RegularOpen.ofSet (π ⁻¹' (RegularOpen.ofSet (smallImage π (V : Set Y)) : Set X)) = V := by
  apply RegularOpen.ext
  let W : RegularOpen X := RegularOpen.ofSet (smallImage π (V : Set Y))
  suffices hcl : closure (π ⁻¹' (W : Set X)) = closure (V : Set Y) by
    rw [RegularOpen.coe_ofSet, hcl, V.interior_closure_coe]
  refine Subset.antisymm (closure_minimal (fun y hy ↦ ?_) isClosed_closure)
    (closure_minimal (fun y hy ↦ ?_) isClosed_closure)
  · by_contra hyV
    let O : Set Y := π ⁻¹' (W : Set X) ∩ (closure (V : Set Y))ᶜ
    have hOo : IsOpen O := (W.isOpen.preimage hπ.continuous).inter isClosed_closure.isOpen_compl
    obtain ⟨z, hz⟩ := hπ.nonempty_smallImage hOo ⟨y, hy, hyV⟩
    have hzW : z ∈ closure (smallImage π (V : Set Y)) := interior_subset <|
      (show smallImage π O ⊆ (W : Set X) from fun x hx ↦ by
        obtain ⟨y', rfl⟩ := hπ.surjective x; exact (mem_smallImage_iff.mp hx y' rfl).1) hz
    obtain ⟨x₀, hx₀O, hx₀V⟩ :=
      mem_closure_iff.mp hzW (smallImage π O) (hπ.isOpen_smallImage hOo) hz
    obtain ⟨y₀, rfl⟩ := hπ.surjective x₀
    exact (mem_smallImage_iff.mp hx₀O y₀ rfl).2
      (subset_closure (mem_smallImage_iff.mp hx₀V y₀ rfl))
  · rw [mem_closure_iff]; intro O hO hyO
    obtain ⟨z, hz⟩ := hπ.nonempty_smallImage (V.isOpen.inter hO) ⟨y, hy, hyO⟩
    obtain ⟨y', rfl⟩ := hπ.surjective z
    exact ⟨y', (mem_smallImage_iff.mp hz y' rfl).2, interior_maximal subset_closure
      (hπ.isOpen_smallImage V.isOpen) (smallImage_mono inter_subset_left hz)⟩

/-- Order isomorphism `RegularOpen X ≃o RegularOpen Y` induced by an irreducible map `π : Y → X`. -/
def IsIrreducibleMap.regularOpenOrderIso [CompactSpace Y] [T2Space X] {π : Y → X}
    (hπ : IsIrreducibleMap π) : RegularOpen X ≃o RegularOpen Y where
  toFun U := RegularOpen.ofSet (π ⁻¹' (U : Set X))
  invFun V := RegularOpen.ofSet (smallImage π (V : Set Y))
  left_inv := hπ.ofSet_smallImage_ofSet_preimage
  right_inv := hπ.ofSet_preimage_ofSet_smallImage
  map_rel_iff' {U₁ U₂} := ⟨fun h ↦ by
      change RegularOpen.ofSet (π ⁻¹' (U₁ : Set X)) ≤ RegularOpen.ofSet (π ⁻¹' (U₂ : Set X)) at h
      have h' := RegularOpen.ofSet_mono (X := X) (smallImage_mono (f := π) h)
      rwa [hπ.ofSet_smallImage_ofSet_preimage U₁, hπ.ofSet_smallImage_ofSet_preimage U₂] at h',
    fun h ↦ RegularOpen.ofSet_mono (preimage_mono h)⟩

@[simp, grind =] lemma IsIrreducibleMap.regularOpenOrderIso_apply [CompactSpace Y] [T2Space X]
    {π : Y → X} (hπ : IsIrreducibleMap π) (U : RegularOpen X) :
    hπ.regularOpenOrderIso U = RegularOpen.ofSet (π ⁻¹' (U : Set X)) := rfl

@[simp, grind =] lemma IsIrreducibleMap.regularOpenOrderIso_symm_apply [CompactSpace Y] [T2Space X]
    {π : Y → X} (hπ : IsIrreducibleMap π) (V : RegularOpen Y) :
    hπ.regularOpenOrderIso.symm V = RegularOpen.ofSet (smallImage π (V : Set Y)) := rfl

/-- Homeomorphism `GleasonCover Y ≃ₜ GleasonCover X` induced by `IsIrreducibleMap π`. -/
def IsIrreducibleMap.gleasonCoverHomeomorph [CompactSpace Y] [T2Space X] {π : Y → X}
    (hπ : IsIrreducibleMap π) : GleasonCover Y ≃ₜ GleasonCover X :=
  StoneSpectrum.homeomorphOfOrderIso hπ.regularOpenOrderIso

@[simp, grind =] lemma IsIrreducibleMap.mem_gleasonCoverHomeomorph [CompactSpace Y] [T2Space X]
    {π : Y → X} (hπ : IsIrreducibleMap π) {p : GleasonCover Y} {U : RegularOpen X} :
    U ∈ hπ.gleasonCoverHomeomorph p ↔ RegularOpen.ofSet (π ⁻¹' (U : Set X)) ∈ p := Iff.rfl

@[simp, grind =] lemma IsIrreducibleMap.mem_gleasonCoverHomeomorph_symm [CompactSpace Y] [T2Space X]
    {π : Y → X} (hπ : IsIrreducibleMap π) {q : GleasonCover X} {V : RegularOpen Y} :
    V ∈ hπ.gleasonCoverHomeomorph.symm q ↔ RegularOpen.ofSet (smallImage π (V : Set Y)) ∈ q :=
  Iff.rfl

/-- `IsIrreducibleMap.gleasonCoverHomeomorph` intertwines `gleasonCoverMap Y` and
`gleasonCoverMap X` along `π`. -/
@[simp] theorem IsIrreducibleMap.gleasonCoverMap_gleasonCoverHomeomorph [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] {π : Y → X} (hπ : IsIrreducibleMap π) (p : GleasonCover Y) :
    gleasonCoverMap X (hπ.gleasonCoverHomeomorph p) = π (gleasonCoverMap Y p) :=
  gleasonCoverMap_eq_iff.mpr fun U hU ↦ hπ.continuous.closure_preimage_subset (U : Set X)
    (RegularOpen.closure_ofSet_subset _ (gleasonCoverMap_mem_closure hU))

/-- Universal Gleason lift `GleasonCover X → Y` across `IsIrreducibleMap π`. -/
noncomputable def IsIrreducibleMap.gleasonCoverLift [T2Space X] [CompactSpace Y]
    [T2Space Y] {π : Y → X} (hπ : IsIrreducibleMap π) : GleasonCover X → Y :=
  gleasonCoverMap Y ∘ hπ.gleasonCoverHomeomorph.symm

/-- Definitional unfolding of `IsIrreducibleMap.gleasonCoverLift`. -/
lemma IsIrreducibleMap.gleasonCoverLift_def [T2Space X] [CompactSpace Y]
    [T2Space Y] {π : Y → X} (hπ : IsIrreducibleMap π) (p : GleasonCover X) :
    hπ.gleasonCoverLift p = gleasonCoverMap Y (hπ.gleasonCoverHomeomorph.symm p) := rfl

/-- `IsIrreducibleMap.gleasonCoverLift` is an irreducible continuous surjection. -/
theorem IsIrreducibleMap.isIrreducibleMap_gleasonCoverLift [T2Space X]
    [CompactSpace Y] [T2Space Y] {π : Y → X} (hπ : IsIrreducibleMap π) :
    IsIrreducibleMap hπ.gleasonCoverLift := by
  refine ⟨continuous_gleasonCoverMap.comp hπ.gleasonCoverHomeomorph.symm.continuous,
    surjective_gleasonCoverMap.comp hπ.gleasonCoverHomeomorph.symm.surjective, fun F hF him ↦ ?_⟩
  rw [gleasonCoverLift, image_comp] at him
  exact hπ.gleasonCoverHomeomorph.symm.injective.image_injective
    ((isIrreducibleMap_gleasonCoverMap.eq_univ_of_isClosed_of_image_eq_univ
      (hπ.gleasonCoverHomeomorph.symm.isClosed_image.mpr hF) him).trans
      (image_univ_of_surjective hπ.gleasonCoverHomeomorph.symm.surjective).symm)

/-- Factorization `π (hπ.gleasonCoverLift p) = gleasonCoverMap X p`. -/
theorem IsIrreducibleMap.comp_gleasonCoverLift [CompactSpace X] [T2Space X] [CompactSpace Y]
    [T2Space Y] {π : Y → X} (hπ : IsIrreducibleMap π) (p : GleasonCover X) :
    π (hπ.gleasonCoverLift p) = gleasonCoverMap X p := by
  rw [gleasonCoverLift_def, ← hπ.gleasonCoverMap_gleasonCoverHomeomorph,
    Homeomorph.apply_symm_apply]

/-- Uniqueness of the Gleason lift: `hπ.gleasonCoverLift` is the unique continuous map
`q : GleasonCover X → Y` satisfying `π ∘ q = gleasonCoverMap X`. -/
theorem IsIrreducibleMap.eq_gleasonCoverLift_of_comp [CompactSpace X] [T2Space X] [CompactSpace Y]
    [T2Space Y] {π : Y → X} (hπ : IsIrreducibleMap π) {q : GleasonCover X → Y}
    (hq : Continuous q) (hcomp : ∀ p, π (q p) = gleasonCoverMap X p) :
    q = hπ.gleasonCoverLift := by
  funext p; by_contra hne
  obtain ⟨O₁, O₂, hO₁, hO₂, hp₁, hp₂, hdisj⟩ := t2_separation hne
  obtain ⟨_, ⟨U, rfl⟩, hpU, hUsub⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open
      (⟨hp₁, hp₂⟩ : p ∈ q ⁻¹' O₁ ∩ hπ.gleasonCoverLift ⁻¹' O₂)
      ((hO₁.preimage hq).inter (hO₂.preimage hπ.isIrreducibleMap_gleasonCoverLift.continuous))
  have hUne : (U : Set X).Nonempty :=
    RegularOpen.coe_nonempty.mpr fun hbot ↦ p.bot_notMem (hbot ▸ StoneSpectrum.mem_basicSet.mp hpU)
  have hcl : ∀ (r : GleasonCover X → Y) (O : Set Y), IsOpen O →
      (∀ z, π (r z) = gleasonCoverMap X z) → StoneSpectrum.basicSet U ⊆ r ⁻¹' O →
      (U : Set X) ⊆ closure (smallImage π O) := fun r O hO hr hsub ↦ by
    rw [← closure_image_eq_closure_smallImage hπ hO]
    refine subset_closure.trans ((image_gleasonCoverMap_basicSet U).symm.subset.trans ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact subset_closure (hr z ▸ mem_image_of_mem π (hsub hz))
  obtain ⟨x₁, hx₁U, hx₁O₁⟩ := mem_closure_iff.mp
    (hcl q O₁ hO₁ hcomp (fun _ hz ↦ (hUsub hz).1) hUne.some_mem) U U.isOpen hUne.some_mem
  obtain ⟨x₂, hx₂, hx₂O₂⟩ := mem_closure_iff.mp
    (hcl _ O₂ hO₂ hπ.comp_gleasonCoverLift (fun _ hz ↦ (hUsub hz).2) hx₁U)
    ((U : Set X) ∩ smallImage π O₁) (U.isOpen.inter (hπ.isOpen_smallImage hO₁)) ⟨hx₁U, hx₁O₁⟩
  exact disjoint_left.mp (disjoint_smallImage_of_surjective hπ.surjective hdisj) hx₂.2 hx₂O₂

end IrreducibleFunctoriality

section HomeomorphAction

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Covariant order isomorphism on `RegularOpen` induced by a homeomorphism `e : X ≃ₜ Y`. -/
def RegularOpen.mapHomeomorph (e : X ≃ₜ Y) : RegularOpen X ≃o RegularOpen Y where
  toFun U := ⟨e.symm ⁻¹' (U : Set X), e.symm.isRegularOpen_preimage.mpr U.isRegularOpen⟩
  invFun V := ⟨e ⁻¹' (V : Set Y), e.isRegularOpen_preimage.mpr V.isRegularOpen⟩
  left_inv _ := RegularOpen.ext (by ext x; simp)
  right_inv _ := RegularOpen.ext (by ext y; simp)
  map_rel_iff' := ⟨fun h x hx ↦ by simpa using @h (e x) (by simpa using hx), fun h _ hy ↦ h hy⟩

@[simp, grind =] lemma RegularOpen.coe_mapHomeomorph (e : X ≃ₜ Y) (U : RegularOpen X) :
    ((RegularOpen.mapHomeomorph e U : RegularOpen Y) : Set Y) = e.symm ⁻¹' (U : Set X) := rfl

@[simp, grind =] lemma RegularOpen.mem_mapHomeomorph_iff {e : X ≃ₜ Y} {U : RegularOpen X} {y : Y} :
    y ∈ RegularOpen.mapHomeomorph e U ↔ e.symm y ∈ U := Iff.rfl

@[simp] lemma RegularOpen.mapHomeomorph_refl :
    RegularOpen.mapHomeomorph (Homeomorph.refl X) = OrderIso.refl (RegularOpen X) := by ext; rfl

@[simp] lemma RegularOpen.mapHomeomorph_symm (e : X ≃ₜ Y) :
    (RegularOpen.mapHomeomorph e).symm = RegularOpen.mapHomeomorph e.symm := rfl

@[simp] lemma RegularOpen.mapHomeomorph_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    RegularOpen.mapHomeomorph (e₁.trans e₂) =
      (RegularOpen.mapHomeomorph e₁).trans (RegularOpen.mapHomeomorph e₂) := by ext; rfl

/-- Covariant homeomorphism `GleasonCover X ≃ₜ GleasonCover Y` induced by `e : X ≃ₜ Y`. -/
def GleasonCover.mapHomeomorph (e : X ≃ₜ Y) : GleasonCover X ≃ₜ GleasonCover Y :=
  StoneSpectrum.homeomorphOfOrderIso (RegularOpen.mapHomeomorph e.symm)

@[simp, grind =] lemma GleasonCover.mem_mapHomeomorph_iff {e : X ≃ₜ Y} {p : GleasonCover X}
    {V : RegularOpen Y} :
    V ∈ GleasonCover.mapHomeomorph e p ↔ RegularOpen.mapHomeomorph e.symm V ∈ p := Iff.rfl

@[simp] lemma GleasonCover.mapHomeomorph_refl :
    GleasonCover.mapHomeomorph (Homeomorph.refl X) = Homeomorph.refl (GleasonCover X) := by ext; rfl

@[simp] lemma GleasonCover.mapHomeomorph_symm (e : X ≃ₜ Y) :
    (GleasonCover.mapHomeomorph e).symm = GleasonCover.mapHomeomorph e.symm := rfl

@[simp] lemma GleasonCover.mapHomeomorph_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    GleasonCover.mapHomeomorph (e₁.trans e₂) =
      (GleasonCover.mapHomeomorph e₁).trans (GleasonCover.mapHomeomorph e₂) := by ext; rfl

@[simp] lemma GleasonCover.preimage_basicSet_mapHomeomorph (e : X ≃ₜ Y) (V : RegularOpen Y) :
    GleasonCover.mapHomeomorph e ⁻¹' StoneSpectrum.basicSet V =
      StoneSpectrum.basicSet (RegularOpen.mapHomeomorph e.symm V) := rfl

/-- `GleasonCover.mapHomeomorph e` intertwines `gleasonCoverMap X` and `gleasonCoverMap Y`. -/
@[simp] theorem GleasonCover.gleasonCoverMap_mapHomeomorph [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] (e : X ≃ₜ Y) (p : GleasonCover X) :
    gleasonCoverMap Y (GleasonCover.mapHomeomorph e p) = e (gleasonCoverMap X p) := by
  refine gleasonCoverMap_eq_iff.mpr fun V hV ↦ ?_
  have him := mem_image_of_mem e
    (gleasonCoverMap_mem_closure (GleasonCover.mem_mapHomeomorph_iff.mp hV))
  rw [e.image_closure, RegularOpen.coe_mapHomeomorph, Homeomorph.symm_symm,
    e.surjective.image_preimage] at him
  exact him

end HomeomorphAction

end TopologicalSpace
