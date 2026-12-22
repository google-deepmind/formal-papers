module

public import PaperLib.Order.Frame.Point

/-!
# Prime-Separated and Sup-Meet Distributive Lattices

Develops the order-theoretic notions of supremum covers (`PaperLib.Order.supCovers`),
meet-prime-separated meet-semilattices (`PaperLib.Order.HasEnoughInfPrimes`), and sup-meet
distributive lattices (`PaperLib.Order.IsSupMeetDistrib`), together with their invariance under
order isomorphisms, the equivalence `PaperLib.Order.isSpatial_iff_hasEnoughInfPrimes` on complete
lattices, canonical positive instances on open-set lattices, linear orders, powersets, pointwise
products, and frames, and concrete counterexamples on the regular opens of `ℚ` and the
five-element diamond lattice `PaperLib.Order.DiamondM3`.

## Main definitions

- `PaperLib.Order.supCovers`: the family of subsets admitting `p` as least upper bound.
- `PaperLib.Order.HasEnoughInfPrimes`: meet-semilattices in which meet-prime elements separate
  non-inequalities.
- `PaperLib.Order.IsSupMeetDistrib`: lattices in which binary meets distribute over arbitrary
  existing joins.
- `PaperLib.Order.DiamondM3`: the five-element modular non-distributive diamond lattice `M₃`.

## Main results

- `PaperLib.Order.mem_supCovers_iff`, `PaperLib.Order.singleton_mem_supCovers`,
  `PaperLib.Order.le_of_mem_supCovers`, `PaperLib.OrderIso.mem_supCovers_image_iff`,
  `PaperLib.TopologicalSpace.Opens.mem_supCovers_top_iff`: API and invariance for supremum covers.
- `PaperLib.Order.hasEnoughInfPrimes_iff_no_max`, `PaperLib.Order.HasEnoughInfPrimes.of_orderIso`,
  `PaperLib.Order.isSpatial_iff_hasEnoughInfPrimes`: lattice criterion, isomorphism invariance, and
  equivalence with spatiality on complete lattices.
- `PaperLib.TopologicalSpace.Opens.instHasEnoughInfPrimes`,
  `PaperLib.LinearOrder.instHasEnoughInfPrimes`, `PaperLib.Set.instHasEnoughInfPrimes`,
  `PaperLib.Pi.infPrime_iff`, `PaperLib.Pi.instHasEnoughInfPrimes`,
  `PaperLib.Order.not_hasEnoughInfPrimes_regularOpensSublocale_rat`: positive instances and the
  pointless regular-open counterexample.
- `PaperLib.Order.IsSupMeetDistrib.of_orderIso`, `PaperLib.Order.Frame.toIsSupMeetDistrib`,
  `PaperLib.Order.IsSupMeetDistrib.supCovers_top_image2_inf`,
  `PaperLib.Order.IsSupMeetDistrib.supCovers_top_finset_inf`: isomorphism invariance, frame
  instance, and cover stability under pairwise and finite meets.
- `PaperLib.Order.not_isSupMeetDistrib_diamondM3`,
  `PaperLib.Order.not_hasEnoughInfPrimes_diamondM3`: failure of both `IsSupMeetDistrib` and
  `HasEnoughInfPrimes` on `PaperLib.Order.DiamondM3`.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, `ISBN 3-540-10111-X`, `MR614752`.
- P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics **3**, Cambridge
  University Press, 1982, `ISBN 0-521-23893-5`, `MR0698074`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.
* Renan Maneli Mezabarba, *Pointless proofs of the Menger and Rothberger games*,
  arXiv:2102.12901 (2021) (source licensed under CC BY 4.0).

## Tags

supremum cover, meet-prime, spatial lattice, sup-meet distributivity, diamond lattice
-/

public section

namespace PaperLib

open _root_.Order

namespace Order

/-! ### Supremum covers -/

section SupCovers

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- The family of subsets `A : Set P` whose least upper bound in `P` is `p`. -/
@[expose]
def supCovers (p : P) : Set (Set P) :=
  {A : Set P | IsLUB A p}

/-- Unfolding equation for `PaperLib.Order.supCovers`. -/
lemma supCovers_def (p : P) : supCovers p = {A : Set P | IsLUB A p} := rfl

/-- A subset `A` belongs to `PaperLib.Order.supCovers p` if and only if `p` is the least upper
bound of `A`. -/
@[simp, grind =]
lemma mem_supCovers_iff {p : P} {A : Set P} : A ∈ supCovers p ↔ IsLUB A p := Iff.rfl

/-- Every singleton `{p}` is a supremum cover of `p`. -/
theorem singleton_mem_supCovers (p : P) : ({p} : Set P) ∈ supCovers p :=
  isLUB_singleton

/-- Every member of a supremum cover of `p` lies below `p`. -/
theorem le_of_mem_supCovers {p : P} {A : Set P} (hA : A ∈ supCovers p) {a : P} (ha : a ∈ A) :
    a ≤ p :=
  hA.1 ha

end SupCovers

end Order

/-- An order isomorphism preserves and reflects `PaperLib.Order.supCovers` under direct image. -/
theorem OrderIso.mem_supCovers_image_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {p : P} {A : Set P} :
    (e '' A) ∈ Order.supCovers (e p) ↔ A ∈ Order.supCovers p := by
  rw [Order.mem_supCovers_iff, Order.mem_supCovers_iff, e.isLUB_image']

/-- In the open-set frame `TopologicalSpace.Opens X`, a family `𝒰` belongs to
`PaperLib.Order.supCovers ⊤` if and only if its union equals `Set.univ`. -/
theorem TopologicalSpace.Opens.mem_supCovers_top_iff {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (TopologicalSpace.Opens X)} :
    𝒰 ∈ Order.supCovers (⊤ : TopologicalSpace.Opens X) ↔
      ⋃ U ∈ 𝒰, (U : Set X) = Set.univ := by
  rw [Order.mem_supCovers_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htop : sSup 𝒰 = ⊤ := h.sSup_eq
    rwa [← TopologicalSpace.Opens.coe_sSup, TopologicalSpace.Opens.coe_eq_univ]
  · have htop : sSup 𝒰 = ⊤ := TopologicalSpace.Opens.ext (by simpa using h)
    simpa only [htop] using isLUB_sSup 𝒰

namespace Order

/-! ### Prime-separated meet-semilattices (`HasEnoughInfPrimes`) -/

/-- A meet-semilattice `P` has enough meet-primes if every non-inequality `¬ a ≤ b` is witnessed
by a meet-prime element `q` (`InfPrime q`) with `b ≤ q` and `¬ a ≤ q`. -/
class HasEnoughInfPrimes (P : Type*) [SemilatticeInf P] : Prop where
  /-- Any failure of `a ≤ b` is separated by a meet-prime element above `b` and not above `a`. -/
  exists_infPrime_le_not_le :
    ∀ ⦃a b : P⦄, ¬ a ≤ b → ∃ q : P, InfPrime q ∧ b ≤ q ∧ ¬ a ≤ q

section HasEnoughInfPrimes

/-- Characterization of `PaperLib.Order.HasEnoughInfPrimes P`. -/
@[grind =]
theorem hasEnoughInfPrimes_iff {P : Type*} [SemilatticeInf P] :
    HasEnoughInfPrimes P ↔
      ∀ ⦃a b : P⦄, ¬ a ≤ b → ∃ q : P, InfPrime q ∧ b ≤ q ∧ ¬ a ≤ q :=
  ⟨fun h ↦ h.exists_infPrime_le_not_le, fun h ↦ ⟨h⟩⟩

/-- Unfolding equation for `PaperLib.Order.HasEnoughInfPrimes`. -/
theorem hasEnoughInfPrimes_def (P : Type*) [SemilatticeInf P] :
    HasEnoughInfPrimes P =
      (∀ ⦃a b : P⦄, ¬ a ≤ b → ∃ q : P, InfPrime q ∧ b ≤ q ∧ ¬ a ≤ q) :=
  propext hasEnoughInfPrimes_iff

/-- On a lattice `P`, `PaperLib.Order.HasEnoughInfPrimes P` is equivalent to prime separation
without the explicit `¬ IsMax q` clause, since `¬ a ≤ q` forces `¬ IsMax q` via `q ⊔ a`. -/
theorem hasEnoughInfPrimes_iff_no_max {P : Type*} [Lattice P] :
    HasEnoughInfPrimes P ↔
      ∀ ⦃a b : P⦄, ¬ a ≤ b →
        ∃ q : P, (∀ ⦃x y : P⦄, x ⊓ y ≤ q → x ≤ q ∨ y ≤ q) ∧ b ≤ q ∧ ¬ a ≤ q := by
  rw [hasEnoughInfPrimes_iff]
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨q, hq, hbq, haq⟩ := h hab
    exact ⟨q, fun _ _ hxy ↦ hq.inf_le.mp hxy, hbq, haq⟩
  · obtain ⟨q, hq, hbq, haq⟩ := h hab
    refine ⟨q, ⟨fun hmax ↦ haq (le_sup_right.trans (hmax le_sup_left)), hq⟩, hbq, haq⟩

end HasEnoughInfPrimes

end Order

/-- Order isomorphisms between meet-semilattices preserve and reflect meet-primality (`InfPrime`).
-/
theorem OrderIso.infPrime_iff {P Q : Type*} [SemilatticeInf P] [SemilatticeInf Q]
    (e : P ≃o Q) {q : P} : InfPrime (e q) ↔ InfPrime q := by
  refine ⟨fun h ↦ ⟨fun hmax ↦ h.not_isMax fun y hy ↦ ?_, fun x y hxy ↦ ?_⟩,
    fun h ↦ ⟨fun hmax ↦ h.not_isMax fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · exact e.symm_apply_le.mp (hmax (e.le_symm_apply.mpr hy))
  · have h' : e x ⊓ e y ≤ e q := by rwa [← map_inf e, e.le_iff_le]
    simpa only [e.le_iff_le] using h.inf_le.mp h'
  · exact e.le_iff_le.mp (hmax (e.monotone hx))
  · have h' : e.symm x ⊓ e.symm y ≤ q := by
      rw [← map_inf e.symm]
      exact e.symm_apply_le.mpr (by simpa using hxy)
    simpa only [e.symm_apply_le] using h.inf_le.mp h'

namespace Order

section HasEnoughInfPrimes

/-- Having enough meet-primes transfers along an order isomorphism of meet-semilattices. -/
theorem HasEnoughInfPrimes.of_orderIso {P Q : Type*} [SemilatticeInf P] [SemilatticeInf Q]
    [HasEnoughInfPrimes P] (e : P ≃o Q) : HasEnoughInfPrimes Q where
  exists_infPrime_le_not_le {a b} hab := by
    have hab' : ¬ e.symm a ≤ e.symm b := fun h ↦ hab (by simpa using e.monotone h)
    obtain ⟨q, hq, hbq, haq⟩ := HasEnoughInfPrimes.exists_infPrime_le_not_le hab'
    exact ⟨e q, PaperLib.OrderIso.infPrime_iff e |>.mpr hq, e.symm_apply_le.mp hbq,
      fun h ↦ haq (e.symm_apply_le.mpr h)⟩

/-- A complete lattice `L` is spatial (`Order.IsSpatial L`) if and only if it has enough
meet-primes (`PaperLib.Order.HasEnoughInfPrimes L`). -/
theorem isSpatial_iff_hasEnoughInfPrimes {L : Type*} [CompleteLattice L] :
    IsSpatial L ↔ HasEnoughInfPrimes L := by
  rw [isSpatial_iff, hasEnoughInfPrimes_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨ξ, hξu, hξv⟩ := h huv
    exact ⟨ξ.primeElement, ξ.primeElement_infPrime, Locale.PT.le_primeElement_iff.mpr hξv,
      fun hle ↦ (Locale.PT.le_primeElement_iff.mp hle) hξu⟩
  · obtain ⟨q, hq, hvq, huq⟩ := h huv
    exact ⟨Locale.PT.ofInfPrime hq, huq, Classical.not_not.mpr hvq⟩

end HasEnoughInfPrimes

end Order

/-- The frame `TopologicalSpace.Opens X` of open subsets of any topological space `X` has enough
meet-primes. -/
instance TopologicalSpace.Opens.instHasEnoughInfPrimes {X : Type*} [TopologicalSpace X] :
    Order.HasEnoughInfPrimes (TopologicalSpace.Opens X) :=
  Order.isSpatial_iff_hasEnoughInfPrimes.mp inferInstance

/-- Every linear order has enough meet-primes, since for `b < a` the element `b` itself is
meet-prime. -/
instance (priority := 100) LinearOrder.instHasEnoughInfPrimes {P : Type*} [LinearOrder P] :
    Order.HasEnoughInfPrimes P where
  exists_infPrime_le_not_le {a b} hab := by
    have hba : b < a := lt_of_not_ge hab
    refine ⟨b, ⟨fun hmax ↦ hba.not_ge (hmax hba.le), fun x y hxy ↦ ?_⟩, le_rfl, hab⟩
    exact inf_le_iff.mp hxy

/-- Every powerset `Set α` has enough meet-primes, realized by complements of singletons. -/
instance Set.instHasEnoughInfPrimes {α : Type*} : Order.HasEnoughInfPrimes (Set α) where
  exists_infPrime_le_not_le {A B} hAB := by
    obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hAB
    refine ⟨({x} : Set α)ᶜ, ⟨fun hmax ↦ ?_, fun U V hUV ↦ ?_⟩, ?_, ?_⟩
    · have hle : ({x} : Set α)ᶜ ≤ Set.univ := le_top
      have htop : Set.univ ≤ ({x} : Set α)ᶜ := hmax hle
      exact htop (Set.mem_univ x) rfl
    · by_cases hxU : x ∈ U
      · by_cases hxV : x ∈ V
        · exact False.elim (hUV ⟨hxU, hxV⟩ rfl)
        · exact Or.inr fun y hy hxy ↦ hxV (hxy ▸ hy)
      · exact Or.inl fun y hy hxy ↦ hxU (hxy ▸ hy)
    · exact fun y hy hxy ↦ hxB (hxy ▸ hy)
    · exact fun hsub ↦ hsub hxA rfl

/-- An element `q` of a product `∀ i, P i` of meet-semilattices with top is meet-prime if and only
if `q i` is meet-prime at a unique coordinate `i` and `q j = ⊤` for all `j ≠ i`. -/
theorem Pi.infPrime_iff {ι : Type*} {P : ι → Type*} [∀ i, SemilatticeInf (P i)]
    [∀ i, OrderTop (P i)] {q : ∀ i, P i} :
    InfPrime q ↔ ∃ i : ι, InfPrime (q i) ∧ ∀ j : ι, j ≠ i → q j = ⊤ := by
  classical
  refine ⟨fun hq ↦ ?_, fun ⟨i, hqi, htop⟩ ↦ ?_⟩
  · have hne : q ≠ ⊤ := not_isMax_iff_ne_top.mp hq.not_isMax
    have hex : ∃ i : ι, q i ≠ ⊤ := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i, hi_ne⟩ := hex
    have hrest : ∀ j : ι, j ≠ i → q j = ⊤ := by
      intro j hji
      let f : ∀ k, P k := fun k ↦ if k = i then ⊤ else q k
      let g : ∀ k, P k := fun k ↦ if k = i then q k else ⊤
      have hfg : f ⊓ g ≤ q := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [f, g]
        · simp [f, g, hk]
      rcases hq.inf_le.mp hfg with hf | hg
      · exact False.elim (hi_ne (top_unique (by simpa [f] using hf i)))
      · exact top_unique (by simpa [g, hji] using hg j)
    refine ⟨i, ⟨not_isMax_iff_ne_top.mpr hi_ne, fun x y hxy ↦ ?_⟩, hrest⟩
    let fx : ∀ k, P k := Function.update q i x
    let fy : ∀ k, P k := Function.update q i y
    have hinf : fx ⊓ fy ≤ q := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa [fx, fy] using hxy
      · simp [fx, fy, hk]
    rcases hq.inf_le.mp hinf with hfx | hfy
    · exact Or.inl (by simpa [fx] using hfx i)
    · exact Or.inr (by simpa [fy] using hfy i)
  · refine ⟨not_isMax_iff_ne_top.mpr fun hqtop ↦ ?_, fun f g hfg ↦ ?_⟩
    · exact hqi.ne_top (congrFun hqtop i)
    · rcases hqi.inf_le.mp (hfg i) with hfi | hgi
      · refine Or.inl fun j ↦ ?_
        by_cases hji : j = i
        · subst hji; exact hfi
        · rw [htop j hji]; exact le_top
      · refine Or.inr fun j ↦ ?_
        by_cases hji : j = i
        · subst hji; exact hgi
        · rw [htop j hji]; exact le_top

/-- Any dependent product of meet-semilattices with top having enough meet-primes has enough
meet-primes. -/
instance Pi.instHasEnoughInfPrimes {ι : Type*} {P : ι → Type*}
    [∀ i, SemilatticeInf (P i)] [∀ i, OrderTop (P i)] [∀ i, Order.HasEnoughInfPrimes (P i)] :
    Order.HasEnoughInfPrimes (∀ i, P i) where
  exists_infPrime_le_not_le {a b} hab := by
    classical
    have hex : ∃ i : ι, ¬ a i ≤ b i := by
      by_contra! hall
      exact hab hall
    obtain ⟨i, hi⟩ := hex
    obtain ⟨p, hp, hbp, hap⟩ := Order.HasEnoughInfPrimes.exists_infPrime_le_not_le hi
    let q : ∀ j, P j := Function.update (⊤ : ∀ j, P j) i p
    refine ⟨q, Pi.infPrime_iff.mpr ⟨i, by simpa [q] using hp, fun j hji ↦ ?_⟩,
      fun j ↦ ?_, fun hle ↦ hap ?_⟩
    · simp [q, hji]
    · by_cases hji : j = i
      · subst hji; simpa [q] using hbp
      · simp [q, hji]
    · simpa [q] using hle i

namespace Order

section HasEnoughInfPrimes

/-- The complete Boolean algebra `TopologicalSpace.Opens.regularOpensSublocale ℚ` of regular open
subsets of `ℚ` does not have enough meet-primes. -/
theorem not_hasEnoughInfPrimes_regularOpensSublocale_rat :
    ¬ HasEnoughInfPrimes (TopologicalSpace.Opens.regularOpensSublocale ℚ) :=
  mt isSpatial_iff_hasEnoughInfPrimes.mpr
    TopologicalSpace.Opens.not_isSpatial_regularOpensSublocale_rat

end HasEnoughInfPrimes

/-! ### Sup-meet distributive lattices (`IsSupMeetDistrib`) -/

/-- A lattice `P` is sup-meet distributive if binary meets distribute over every existing join:
whenever `IsLUB A s`, one has `IsLUB ((fun a ↦ a ⊓ b) '' A) (s ⊓ b)` for every `b : P`. -/
class IsSupMeetDistrib (P : Type*) [Lattice P] : Prop where
  /-- Binary meet on the right preserves every least upper bound. -/
  isLUB_inf_image :
    ∀ ⦃A : Set P⦄ ⦃s : P⦄ (b : P), IsLUB A s → IsLUB ((fun a ↦ a ⊓ b) '' A) (s ⊓ b)

section IsSupMeetDistrib

/-- Characterization of `PaperLib.Order.IsSupMeetDistrib P`. -/
@[grind =]
theorem isSupMeetDistrib_iff {P : Type*} [Lattice P] :
    IsSupMeetDistrib P ↔
      ∀ ⦃A : Set P⦄ ⦃s : P⦄ (b : P), IsLUB A s → IsLUB ((fun a ↦ a ⊓ b) '' A) (s ⊓ b) :=
  ⟨fun h ↦ h.isLUB_inf_image, fun h ↦ ⟨h⟩⟩

/-- Unfolding equation for `PaperLib.Order.IsSupMeetDistrib`. -/
theorem isSupMeetDistrib_def (P : Type*) [Lattice P] :
    IsSupMeetDistrib P =
      (∀ ⦃A : Set P⦄ ⦃s : P⦄ (b : P), IsLUB A s → IsLUB ((fun a ↦ a ⊓ b) '' A) (s ⊓ b)) :=
  propext isSupMeetDistrib_iff

/-- Sup-meet distributivity transfers along an order isomorphism of lattices. -/
theorem IsSupMeetDistrib.of_orderIso {P Q : Type*} [Lattice P] [Lattice Q]
    [IsSupMeetDistrib P] (e : P ≃o Q) : IsSupMeetDistrib Q where
  isLUB_inf_image A s b hA := by
    have hpre : IsLUB (e.symm '' A) (e.symm s) := e.symm.isLUB_image.mpr (by simpa using hA)
    have hdist := IsSupMeetDistrib.isLUB_inf_image (e.symm b) hpre
    have himg : IsLUB (e '' ((fun a ↦ a ⊓ e.symm b) '' (e.symm '' A))) (e (e.symm s ⊓ e.symm b)) :=
      e.isLUB_image'.mpr hdist
    have heq : e '' ((fun a ↦ a ⊓ e.symm b) '' (e.symm '' A)) = (fun a ↦ a ⊓ b) '' A := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨a, haA, rfl⟩
        exact ⟨a, haA, by rw [map_inf e, e.apply_symm_apply, e.apply_symm_apply]⟩
      · rintro ⟨a, haA, rfl⟩
        exact ⟨a, haA, by rw [map_inf e, e.apply_symm_apply, e.apply_symm_apply]⟩
    rw [heq, map_inf e, e.apply_symm_apply, e.apply_symm_apply] at himg
    exact himg

/-- Every frame (`Order.Frame`) is sup-meet distributive. -/
instance (priority := 100) Frame.toIsSupMeetDistrib {L : Type*} [_root_.Order.Frame L] :
    IsSupMeetDistrib L where
  isLUB_inf_image A s b hA := by
    have hs : s = sSup A := hA.sSup_eq.symm
    have hEq : s ⊓ b = sSup ((fun a ↦ a ⊓ b) '' A) := by
      rw [hs, inf_comm, inf_sSup_eq, sSup_image]
      refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
      · rw [inf_comm]; exact le_iSup₂ (f := fun x _ ↦ x ⊓ b) a ha
      · rw [inf_comm]; exact le_iSup₂ (f := fun x _ ↦ b ⊓ x) a ha
    rw [hEq]
    exact isLUB_sSup _

/-- In a sup-meet distributive lattice, pairwise meets of two sets with least upper bounds `s` and
`t` have least upper bound `s ⊓ t`. -/
theorem IsSupMeetDistrib.isLUB_image2_inf {P : Type*} [Lattice P] [IsSupMeetDistrib P]
    {A B : Set P} {s t : P} (hA : IsLUB A s) (hB : IsLUB B t) :
    IsLUB {c : P | ∃ a ∈ A, ∃ b ∈ B, a ⊓ b = c} (s ⊓ t) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro c ⟨a, ha, b, hb, rfl⟩
    exact inf_le_inf (hA.1 ha) (hB.1 hb)
  · have hleft : ∀ a ∈ A, a ⊓ t ≤ u := by
      intro a ha
      have hBa := IsSupMeetDistrib.isLUB_inf_image a hB
      rw [inf_comm t a] at hBa
      refine hBa.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      dsimp only
      rw [inf_comm]
      exact hu ⟨a, ha, b, hb, rfl⟩
    have hAt := IsSupMeetDistrib.isLUB_inf_image t hA
    refine hAt.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hleft a ha

/-- In a sup-meet distributive lattice with `⊤`, the pairwise meet of two supremum covers of `⊤`
is again a supremum cover of `⊤`. -/
theorem IsSupMeetDistrib.supCovers_top_image2_inf {P : Type*} [Lattice P] [OrderTop P]
    [IsSupMeetDistrib P] {A B : Set P} (hA : A ∈ supCovers (⊤ : P))
    (hB : B ∈ supCovers (⊤ : P)) :
    {c : P | ∃ a ∈ A, ∃ b ∈ B, a ⊓ b = c} ∈ supCovers (⊤ : P) := by
  rw [mem_supCovers_iff] at hA hB ⊢
  simpa only [top_inf_eq] using IsSupMeetDistrib.isLUB_image2_inf hA hB

/-- In a sup-meet distributive bounded lattice, the finite meet of a nonempty `Finset`-indexed
family of supremum covers of `⊤` is again a supremum cover of `⊤`. -/
theorem IsSupMeetDistrib.supCovers_top_finset_inf {P ι : Type*} [Lattice P] [BoundedOrder P]
    [IsSupMeetDistrib P] {s : Finset ι} (hs : s.Nonempty) {A : ι → Set P}
    (hA : ∀ i ∈ s, A i ∈ supCovers (⊤ : P)) :
    {x : P | ∃ f : ι → P, (∀ i ∈ s, f i ∈ A i) ∧ s.inf f = x} ∈ supCovers (⊤ : P) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    have heq : {x : P | ∃ f : ι → P, (∀ j ∈ ({i} : Finset ι), f j ∈ A j) ∧
        ({i} : Finset ι).inf f = x} = A i := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Finset.inf_singleton]
      exact ⟨fun ⟨_, hf, hfx⟩ ↦ hfx ▸ hf, fun hx ↦ ⟨fun _ ↦ x, hx, rfl⟩⟩
    rw [heq]
    exact hA i (Finset.mem_singleton_self i)
  | cons i t hit _ ih =>
    have hAi : A i ∈ supCovers (⊤ : P) := hA i (Finset.mem_cons_self i t)
    have hAt : {x : P | ∃ g : ι → P, (∀ j ∈ t, g j ∈ A j) ∧ t.inf g = x} ∈ supCovers (⊤ : P) :=
      ih fun j hj ↦ hA j (Finset.mem_cons_of_mem hj)
    have hcomb := IsSupMeetDistrib.supCovers_top_image2_inf hAi hAt
    have heq : {x : P | ∃ f : ι → P, (∀ j ∈ Finset.cons i t hit, f j ∈ A j) ∧
        (Finset.cons i t hit).inf f = x} =
        {c : P | ∃ a ∈ A i,
          ∃ b ∈ {x : P | ∃ g : ι → P, (∀ j ∈ t, g j ∈ A j) ∧ t.inf g = x}, a ⊓ b = c} := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_cons, forall_eq_or_imp, Finset.inf_cons]
      constructor
      · rintro ⟨f, ⟨hfi, hft⟩, rfl⟩
        exact ⟨f i, hfi, t.inf f, ⟨f, hft, rfl⟩, rfl⟩
      · rintro ⟨a, ha, b, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨Function.update g i a, ⟨by simpa using ha, fun j hj ↦ ?_⟩, ?_⟩
        · have hji : j ≠ i := fun h ↦ hit (h ▸ hj)
          simpa [hji] using hg j hj
        · have hinf : t.inf (Function.update g i a) = t.inf g :=
            Finset.inf_congr rfl fun j hj ↦ by
              have hji : j ≠ i := fun h ↦ hit (h ▸ hj)
              simp [hji]
          simp [hinf]
    rw [heq]
    exact hcomb

end IsSupMeetDistrib

/-! ### Five-element diamond lattice `M₃` counterexample -/

/-- The five-element modular non-distributive diamond lattice `M₃`, consisting of `bot`, three
incomparable atoms `atom 0`, `atom 1`, `atom 2`, and `top`. -/
inductive DiamondM3 : Type
  /-- Bottom element `⊥` of `M₃`. -/
  | bot : DiamondM3
  /-- Atom indexed by `i : Fin 3` in `M₃`. -/
  | atom (i : Fin 3) : DiamondM3
  /-- Top element `⊤` of `M₃`. -/
  | top : DiamondM3

namespace DiamondM3

/-- Explicit kernel-reducible decidable equality on `PaperLib.Order.DiamondM3`. -/
instance instDecidableEq : DecidableEq DiamondM3
  | .bot, .bot => isTrue rfl
  | .bot, .atom _ => isFalse (fun h ↦ nomatch h)
  | .bot, .top => isFalse (fun h ↦ nomatch h)
  | .atom _, .bot => isFalse (fun h ↦ nomatch h)
  | .atom i, .atom j =>
    match decEq i j with
    | isTrue h => isTrue (congrArg atom h)
    | isFalse h => isFalse (fun heq ↦ h (atom.inj heq))
  | .atom _, .top => isFalse (fun h ↦ nomatch h)
  | .top, .bot => isFalse (fun h ↦ nomatch h)
  | .top, .atom _ => isFalse (fun h ↦ nomatch h)
  | .top, .top => isTrue rfl

/-- Bottom element of `PaperLib.Order.DiamondM3`. -/
instance instBot : Bot DiamondM3 := ⟨bot⟩

/-- Top element of `PaperLib.Order.DiamondM3`. -/
instance instTop : Top DiamondM3 := ⟨top⟩

/-- The bottom element `⊥` of `PaperLib.Order.DiamondM3` equals `DiamondM3.bot`. -/
@[simp] lemma bot_eq : (⊥ : DiamondM3) = bot := rfl

/-- The top element `⊤` of `PaperLib.Order.DiamondM3` equals `DiamondM3.top`. -/
@[simp] lemma top_eq : (⊤ : DiamondM3) = top := rfl

/-- Partial order on `PaperLib.Order.DiamondM3`: `x ≤ y ↔ x = bot ∨ y = top ∨ x = y`. -/
instance instPartialOrder : PartialOrder DiamondM3 where
  le x y := x = bot ∨ y = top ∨ x = y
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl <;> first | cases h | exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl | rfl <;> rcases hyx with h₁ | h₂ | h₃ <;>
      first | rfl | exact h₁.symm | exact h₂ | exact h₃.symm | cases h₁ | cases h₂

/-- Definitional characterization of `≤` on `PaperLib.Order.DiamondM3`. -/
@[grind =]
lemma le_def {x y : DiamondM3} : x ≤ y ↔ x = bot ∨ y = top ∨ x = y := Iff.rfl

/-- Bounded order on `PaperLib.Order.DiamondM3`. -/
instance instBoundedOrder : BoundedOrder DiamondM3 where
  bot := bot
  bot_le _ := Or.inl rfl
  top := top
  le_top _ := Or.inr (Or.inl rfl)

/-- `PaperLib.Order.DiamondM3` is nontrivial because `bot ≠ top`. -/
instance instNontrivial : Nontrivial DiamondM3 :=
  ⟨⟨bot, top, fun h ↦ nomatch h⟩⟩

/-- Binary join operation on `PaperLib.Order.DiamondM3`. -/
@[expose]
def sup : DiamondM3 → DiamondM3 → DiamondM3
  | bot, y => y
  | x, bot => x
  | top, _ => top
  | _, top => top
  | atom i, atom j => if i = j then atom i else top

/-- Binary meet operation on `PaperLib.Order.DiamondM3`. -/
@[expose]
def inf : DiamondM3 → DiamondM3 → DiamondM3
  | bot, _ => bot
  | _, bot => bot
  | top, y => y
  | x, top => x
  | atom i, atom j => if i = j then atom i else bot

/-- Least-upper-bound characterization of `DiamondM3.sup`. -/
lemma sup_le_iff_aux (x y z : DiamondM3) : sup x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> rcases z with _ | k | _ <;>
    simp only [sup, le_def, reduceCtorEq, atom.injEq, or_self, or_true, true_or, false_or,
      or_false, true_and, and_true, false_and, and_false]
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false, reduceCtorEq, false_or, false_iff, not_and]
      rintro rfl
      exact Ne.symm hij

/-- Greatest-lower-bound characterization of `DiamondM3.inf`. -/
lemma le_inf_iff_aux (x y z : DiamondM3) : z ≤ inf x y ↔ z ≤ x ∧ z ≤ y := by
  rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> rcases z with _ | k | _ <;>
    simp only [inf, le_def, reduceCtorEq, atom.injEq, or_self, or_true, true_or, false_or,
      or_false, true_and, and_true, false_and, and_false]
  · by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false, reduceCtorEq, or_false, false_iff, not_and]
      rintro rfl
      exact hij
  · by_cases hij : i = j <;> simp [hij]

/-- Lattice structure on `PaperLib.Order.DiamondM3`. -/
instance instLattice : Lattice DiamondM3 where
  sup := sup
  le_sup_left x y := ((sup_le_iff_aux x y (sup x y)).mp le_rfl).1
  le_sup_right x y := ((sup_le_iff_aux x y (sup x y)).mp le_rfl).2
  sup_le x y z h₁ h₂ := (sup_le_iff_aux x y z).mpr ⟨h₁, h₂⟩
  inf := inf
  inf_le_left x y := ((le_inf_iff_aux x y (inf x y)).mp le_rfl).1
  inf_le_right x y := ((le_inf_iff_aux x y (inf x y)).mp le_rfl).2
  le_inf x y z h₁ h₂ := (le_inf_iff_aux y z x).mpr ⟨h₁, h₂⟩

/-- Unfolding equation for `⊔` on `PaperLib.Order.DiamondM3`. -/
lemma sup_def (x y : DiamondM3) : x ⊔ y = sup x y := rfl

/-- Unfolding equation for `⊓` on `PaperLib.Order.DiamondM3`. -/
lemma inf_def (x y : DiamondM3) : x ⊓ y = inf x y := rfl

/-- Distinct atoms of `PaperLib.Order.DiamondM3` join to `DiamondM3.top`. -/
@[simp]
lemma atom_sup_atom_of_ne {i j : Fin 3} (h : i ≠ j) : atom i ⊔ atom j = top := by
  simp [sup_def, sup, h]

/-- Distinct atoms of `PaperLib.Order.DiamondM3` meet to `DiamondM3.bot`. -/
@[simp]
lemma atom_inf_atom_of_ne {i j : Fin 3} (h : i ≠ j) : atom i ⊓ atom j = bot := by
  simp [inf_def, inf, h]

/-- Meeting `DiamondM3.top` on the left is the identity. -/
lemma top_inf_eq (x : DiamondM3) : top ⊓ x = x := by
  cases x <;> rfl

end DiamondM3

/-- The five-element diamond lattice `PaperLib.Order.DiamondM3` is not sup-meet distributive. -/
theorem not_isSupMeetDistrib_diamondM3 : ¬ IsSupMeetDistrib DiamondM3 := by
  intro h
  have hlub : IsLUB ({DiamondM3.atom 0, DiamondM3.atom 1} : Set DiamondM3) DiamondM3.top := by
    simpa [DiamondM3.atom_sup_atom_of_ne (by decide : (0 : Fin 3) ≠ 1)] using
      (isLUB_pair (a := DiamondM3.atom 0) (b := DiamondM3.atom 1))
  have himg := h.isLUB_inf_image (DiamondM3.atom 2) hlub
  have heq : (fun a : DiamondM3 ↦ a ⊓ DiamondM3.atom 2) '' {DiamondM3.atom 0, DiamondM3.atom 1} =
      {DiamondM3.bot} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · exact DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 2)
      · exact DiamondM3.atom_inf_atom_of_ne (by decide : (1 : Fin 3) ≠ 2)
    · rintro rfl
      exact ⟨DiamondM3.atom 0, Or.inl rfl, DiamondM3.atom_inf_atom_of_ne (by decide)⟩
  rw [heq, DiamondM3.top_inf_eq] at himg
  have hbot := IsLUB.unique himg isLUB_singleton
  exact nomatch hbot

/-- The five-element diamond lattice `PaperLib.Order.DiamondM3` does not have enough meet-primes.
-/
theorem not_hasEnoughInfPrimes_diamondM3 : ¬ HasEnoughInfPrimes DiamondM3 := by
  intro h
  have hnot : ¬ DiamondM3.top ≤ DiamondM3.bot := by
    simp [DiamondM3.le_def]
  obtain ⟨q, hq, _, hntop⟩ := h.exists_infPrime_le_not_le hnot
  cases q with
  | bot =>
    have hinf : DiamondM3.atom 0 ⊓ DiamondM3.atom 1 ≤ DiamondM3.bot := by
      rw [DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rcases hq.inf_le.mp hinf with h | h <;> simp [DiamondM3.le_def] at h
  | top =>
    exact hntop le_rfl
  | atom i =>
    fin_cases i
    · have hinf : DiamondM3.atom 1 ⊓ DiamondM3.atom 2 ≤ DiamondM3.atom 0 := by
        rw [DiamondM3.atom_inf_atom_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        exact Or.inl rfl
      rcases hq.inf_le.mp hinf with h1 | h2
      · simp [DiamondM3.le_def] at h1
      · simp [DiamondM3.le_def] at h2
    · have hinf : DiamondM3.atom 0 ⊓ DiamondM3.atom 2 ≤ DiamondM3.atom 1 := by
        rw [DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        exact Or.inl rfl
      rcases hq.inf_le.mp hinf with h0 | h2
      · simp [DiamondM3.le_def] at h0
      · simp [DiamondM3.le_def] at h2
    · have hinf : DiamondM3.atom 0 ⊓ DiamondM3.atom 1 ≤ DiamondM3.atom 2 := by
        rw [DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 1)]
        exact Or.inl rfl
      rcases hq.inf_le.mp hinf with h0 | h1
      · simp [DiamondM3.le_def] at h0
      · simp [DiamondM3.le_def] at h1

end Order

end PaperLib
