module

public import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# Combinatorial Consequences of Martin's Axiom: Almost-Disjoint Coding and Suslin's Hypothesis

Foundational combinatorial consequences (under standard Lean axioms) of Martin's Axiom
`Cardinal.MartinsAxiom κ`,
the Proper Forcing Axiom `Forcing.ProperForcingAxiom`, and Martin's Maximum
`Forcing.MartinsMaximum`:

1. **Solovay's almost-disjoint coding and cardinal exponentiation under `MA(κ)`**:
   the canonical almost-disjoint coding poset `Forcing.AlmostDisjointCond A` on an almost-disjoint
   family `A : Set (Set ℕ)` satisfies `Order.HasKnasterCondition` (being $\sigma$-centered) and
   `Order.HasCountableChainCondition`. Under `Cardinal.MartinsAxiom κ`, every subset `X ⊆ A` of an
   almost-disjoint family of infinite subsets of `ℕ` with `#A ≤ κ` is coded by a single `S : Set ℕ`
   via `(S ∩ a).Finite ↔ a ∈ X`. Combining this with an explicit continuum-sized almost-disjoint
   family of binary branch codes proves `2 ^ lam = 𝔠` for all `ℵ₀ ≤ lam ≤ κ`
   (`Cardinal.MartinsAxiom.two_power_eq_continuum`), yielding `2 ^ ℵ₁ = 𝔠` under both `PFA` and
   `MM`.
2. **Set-theoretic trees, Suslin trees, and Suslin's Hypothesis (`SH`)**:
   `Order.IsSetTheoreticTree`, `Order.treeHeight`, `Order.IsTreeAntichain`, `Order.IsTreeChain`,
   `Order.IsSuslinTree`, and the ZFC-independent proposition `Order.SuslinHypothesis` (strictly a
   `Prop`, never an axiom). Pruning any Suslin tree `T` to nodes with uncountably many successors
   yields a nonempty `ccc` forcing preorder `OrderDual` on which `MA(ℵ₁)` produces an uncountable
   chain, proving `Order.suslinHypothesis_of_martinsAxiom_aleph_one`,
   `Order.suslinHypothesis_of_properForcingAxiom`, and `Order.suslinHypothesis_of_martinsMaximum`,
   together with concrete `[Nontrivial]` positive and negative tree witnesses.

## Main declarations

- `Forcing.IsAlmostDisjointFamily`, `Forcing.AlmostDisjointCond`,
  `Forcing.AlmostDisjointCond.instNontrivial`,
  `Forcing.AlmostDisjointCond.instHasKnasterCondition`,
  `Forcing.AlmostDisjointCond.hasCountableChainCondition`,
  `Forcing.exists_almostDisjoint_coding_of_martinsAxiom`,
  `Forcing.exists_continuum_almostDisjointFamily`.
- `Cardinal.MartinsAxiom.two_power_eq_continuum`,
  `Cardinal.MartinsAxiomFull.two_power_eq_continuum`,
  `Forcing.ProperForcingAxiom.two_power_aleph_one_eq_continuum`,
  `Forcing.MartinsMaximum.two_power_aleph_one_eq_continuum`.
- `Order.IsSetTheoreticTree`, `Order.treeHeight`, `Order.IsTreeAntichain`, `Order.IsTreeChain`,
  `Order.IsSuslinTree`, `Order.SuslinHypothesis`,
  `Order.suslinHypothesis_of_martinsAxiom_aleph_one`,
  `Order.suslinHypothesis_of_properForcingAxiom`,
  `Order.suslinHypothesis_of_martinsMaximum`,
  `Order.nontrivial_isSetTheoreticTree_and_not_isSuslinTree`.
-/

@[expose] public section

universe u

open Cardinal Ordinal

namespace Forcing

/-! ### 1. Solovay's Almost-Disjoint Coding and Cardinal Exponentiation under `MA(κ)` -/

section AlmostDisjointCoding

/-- A family `A : Set (Set ℕ)` is an *almost-disjoint family* if every `a ∈ A` is infinite and any
two distinct `a, b ∈ A` have finite intersection `(a ∩ b).Finite`. -/
def IsAlmostDisjointFamily (A : Set (Set ℕ)) : Prop :=
  (∀ a ∈ A, a.Infinite) ∧ A.Pairwise fun a b ↦ (a ∩ b).Finite

theorem isAlmostDisjointFamily_def (A : Set (Set ℕ)) :
    IsAlmostDisjointFamily A =
      ((∀ a ∈ A, a.Infinite) ∧ A.Pairwise fun a b ↦ (a ∩ b).Finite) := rfl

@[simp, grind =]
theorem isAlmostDisjointFamily_iff {A : Set (Set ℕ)} :
    IsAlmostDisjointFamily A ↔
      (∀ a ∈ A, a.Infinite) ∧ A.Pairwise fun a b ↦ (a ∩ b).Finite := Iff.rfl

/-- Conditions of **Solovay's almost-disjoint coding poset** for a subfamily `A : Set (Set ℕ)`:
a pair `(stem, side)` where `stem : Finset ℕ` is a finite approximation to the coding set and
`side : Finset A` records finitely many members of `A` forbidden from acquiring new elements of the
coding set beyond `stem`. -/
@[ext]
structure AlmostDisjointCond (A : Set (Set ℕ)) where
  /-- Finite initial approximation to the coding subset of `ℕ`. -/
  stem : Finset ℕ
  /-- Finite collection of members of `A` restrained outside `stem`. -/
  side : Finset A

/-- Downward forcing preorder on `AlmostDisjointCond A`: `q ≤ p` iff `q` extends `p.stem`, extends
`p.side`, and adds no new elements of `ℕ` belonging to any `a ∈ p.side`. -/
instance AlmostDisjointCond.instPreorder (A : Set (Set ℕ)) : Preorder (AlmostDisjointCond A) where
  le q p := p.stem ⊆ q.stem ∧ p.side ⊆ q.side ∧
    ∀ a ∈ p.side, ∀ n ∈ q.stem, n ∉ p.stem → n ∉ a.val
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ hn hnot ↦ (hnot hn).elim⟩
  le_trans r q p hrq hqp :=
    ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun a ha n hnr hnp ↦ by
      by_cases hnq : n ∈ q.stem
      · exact hqp.2.2 a ha n hnq hnp
      · exact hrq.2.2 a (hqp.2.1 ha) n hnr hnq⟩

/-- `AlmostDisjointCond A` is nonempty, witnessed by the empty condition `⟨∅, ∅⟩`. -/
instance AlmostDisjointCond.instNonempty (A : Set (Set ℕ)) : Nonempty (AlmostDisjointCond A) :=
  ⟨⟨∅, ∅⟩⟩

/-- `AlmostDisjointCond A` is nontrivial for every family `A`, witnessed by `⟨∅, ∅⟩ ≠ ⟨{0}, ∅⟩`. -/
instance AlmostDisjointCond.instNontrivial (A : Set (Set ℕ)) :
    Nontrivial (AlmostDisjointCond A) :=
  ⟨⟨∅, ∅⟩, ⟨{0}, ∅⟩, fun h ↦
    (Finset.singleton_nonempty 0).ne_empty (congrArg AlmostDisjointCond.stem h).symm⟩

/-- Two conditions with the same finite stem are always compatible in `AlmostDisjointCond A`. -/
theorem AlmostDisjointCond.compatible_of_stem_eq {A : Set (Set ℕ)}
    {p q : AlmostDisjointCond A} (h : p.stem = q.stem) : Order.Compatible p q := by
  classical
  exact Order.compatible_iff.mpr ⟨⟨p.stem, p.side ∪ q.side⟩,
    ⟨Finset.Subset.refl _, Finset.subset_union_left, fun _ _ _ hn hnot ↦ (hnot hn).elim⟩,
    ⟨by rw [h], Finset.subset_union_right, fun _ _ _ hn hnot ↦ (hnot (h ▸ hn)).elim⟩⟩

/-- **Solovay's coding poset satisfies Knaster's condition** ($\sigma$-centered via `stem`). -/
instance AlmostDisjointCond.instHasKnasterCondition (A : Set (Set ℕ)) :
    Order.HasKnasterCondition (AlmostDisjointCond A) := by
  refine ⟨fun S hS ↦ ?_⟩
  obtain ⟨s, hs⟩ :=
    Set.exists_uncountable_fiber_of_countable (f := fun p : AlmostDisjointCond A ↦ p.stem) hS
  refine ⟨S ∩ {p | p.stem = s}, Set.inter_subset_left, hs, fun p hp q hq _ ↦
    compatible_of_stem_eq (hp.2.trans hq.2.symm)⟩

/-- **Solovay's coding poset satisfies `ccc`**. -/
theorem AlmostDisjointCond.hasCountableChainCondition (A : Set (Set ℕ)) :
    Order.HasCountableChainCondition (AlmostDisjointCond A) :=
  Order.HasKnasterCondition.hasCountableChainCondition

/-- **Solovay's Almost-Disjoint Coding Theorem**: under `Cardinal.MartinsAxiom κ`, for any
almost-disjoint family `A : Set (Set ℕ)` with `#A ≤ κ` and any subset `X ⊆ A`, there exists
`S : Set ℕ` such that for every `a ∈ A`, `(S ∩ a).Finite ↔ a ∈ X`. -/
theorem exists_almostDisjoint_coding_of_martinsAxiom {κ : Cardinal.{u}}
    (hMA : Cardinal.MartinsAxiom.{u} κ) {A : Set (Set ℕ)} (hAD : IsAlmostDisjointFamily A)
    (hcard : Cardinal.lift.{u, 0} #A ≤ κ) (X : Set A) :
    ∃ S : Set ℕ, ∀ a : A, (S ∩ a.val).Finite ↔ a ∈ X := by
  classical
  by_cases hκ : ℵ₀ ≤ κ
  · let Xset : Set (Set ℕ) := Subtype.val '' X
    let P := ULift.{u} (AlmostDisjointCond Xset)
    have hccc : Order.HasCountableChainCondition P := by
      refine ⟨fun B hB ↦ ?_⟩
      let img : Set (AlmostDisjointCond Xset) := ULift.down '' B
      have himg : Order.IsForcingAntichain img :=
        Order.isForcingAntichain_iff.mpr fun _ hp _ hq hne ↦ by
          rcases hp with ⟨p, hp, rfl⟩
          rcases hq with ⟨q, hq, rfl⟩
          have hpq : p ≠ q := fun h ↦ hne (congrArg ULift.down h)
          refine Order.incompatible_iff.mpr fun hcomp ↦ ?_
          obtain ⟨r, hrp, hrq⟩ := Order.compatible_iff.mp hcomp
          exact Order.incompatible_iff.mp (Order.isForcingAntichain_iff.mp hB hp hq hpq)
            (Order.compatible_iff.mpr ⟨ULift.up r, hrp, hrq⟩)
      have hcnt :=
        (AlmostDisjointCond.hasCountableChainCondition Xset).countable_of_isForcingAntichain himg
      exact Set.countable_of_injective_of_countable_image ULift.down_injective.injOn hcnt
    let D_restr (x : Xset) : Set P := {p | x ∈ p.down.side}
    let D_meet (a : A) (n : ℕ) : Set P := {p | ∃ m ≥ n, m ∈ p.down.stem ∧ m ∈ a.val}
    let 𝒟 : Set (Set P) :=
      Set.range D_restr ∪ Set.range (fun z : {a : A // a ∉ X} × ℕ ↦ D_meet z.1.val z.2)
    have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
      rintro D (⟨x, rfl⟩ | ⟨⟨⟨a, haX⟩, n⟩, rfl⟩)
      · rw [Order.isDenseSet_iff]
        intro p
        refine ⟨ULift.up ⟨p.down.stem, insert x p.down.side⟩, Finset.mem_insert_self x _, ?_⟩
        exact ⟨Finset.Subset.refl _, Finset.subset_insert _ _,
          fun _ _ _ hm hnot ↦ (hnot hm).elim⟩
      · rw [Order.isDenseSet_iff]
        intro p
        have hfin : (⋃ x ∈ p.down.side, a.val ∩ x.val).Finite :=
          p.down.side.finite_toSet.biUnion fun x _ ↦ by
            obtain ⟨b, hbX, hbx⟩ := x.property
            exact hAD.2 a.property (hbx ▸ b.property) fun hEq ↦ haX (Subtype.ext
                (hEq.trans hbx.symm) ▸ hbX)
        have hfin' : ((Finset.range n : Set ℕ) ∪ ⋃ x ∈ p.down.side, a.val ∩ x.val).Finite :=
          (Finset.finite_toSet _).union hfin
        obtain ⟨m, hma, hmnot⟩ := ((hAD.1 a.val a.property).sdiff hfin').nonempty
        have hmn : n ≤ m := by
          by_contra hlt
          exact hmnot (.inl (Finset.mem_range.mpr (not_le.mp hlt)))
        have hm_notin : ∀ x ∈ p.down.side, m ∉ x.val := fun x hx hmx ↦
          hmnot (.inr (Set.mem_biUnion hx ⟨hma, hmx⟩))
        refine ⟨ULift.up ⟨insert m p.down.stem, p.down.side⟩,
          ⟨m, hmn, Finset.mem_insert_self m _, hma⟩, ?_⟩
        refine ⟨Finset.subset_insert _ _, Finset.Subset.refl _, fun x hx k hk hkp ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hmem
        · exact hm_notin x hx
        · exact (hkp hmem).elim
    have hcard𝒟 : #𝒟 ≤ κ := by
      have hXset_le : Cardinal.lift.{u, 0} #Xset ≤ κ := by
        calc Cardinal.lift.{u, 0} #Xset
            ≤ Cardinal.lift.{u, 0} #A :=
              Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset
                (by rintro _ ⟨b, _, rfl⟩; exact b.property))
          _ ≤ κ := hcard
      have h1 : #(Set.range D_restr) ≤ κ := by
        simpa [Cardinal.lift_id] using
          (Cardinal.mk_range_le_lift (f := D_restr)).trans hXset_le
      have h2 : #(Set.range (fun z : {a : A // a ∉ X} × ℕ ↦ D_meet z.1.val z.2)) ≤ κ := by
        have hsub : #({a : A // a ∉ X}) ≤ #A := Cardinal.mk_subtype_le _
        calc #(Set.range (fun z : {a : A // a ∉ X} × ℕ ↦ D_meet z.1.val z.2))
            ≤ Cardinal.lift.{u, 0} #({a : A // a ∉ X} × ℕ) := by
              simpa [Cardinal.lift_id] using
                (Cardinal.mk_range_le_lift (f := fun z : {a : A // a ∉ X} × ℕ ↦ D_meet z.1.val z.2))
          _ = Cardinal.lift.{u, 0} #({a : A // a ∉ X}) * ℵ₀ := by
              rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_mul, Cardinal.lift_id,
                Cardinal.lift_id, Cardinal.lift_aleph0]
          _ ≤ Cardinal.lift.{u, 0} #A * ℵ₀ := mul_le_mul' (Cardinal.lift_le.mpr hsub) le_rfl
          _ ≤ κ * κ := mul_le_mul' hcard hκ
          _ = κ := Cardinal.mul_eq_self hκ
      exact (Cardinal.mk_union_le _ _).trans
        ((add_le_add h1 h2).trans (by rw [Cardinal.add_eq_self hκ]))
    obtain ⟨G, hG⟩ := (Cardinal.martinsAxiom_iff.mp hMA) P hccc 𝒟 hdense hcard𝒟
    let S : Set ℕ := ⋃ p ∈ (G : Set P), (p.down.stem : Set ℕ)
    refine ⟨S, fun a ↦ ⟨fun hfin ↦ ?_, fun haX ↦ ?_⟩⟩
    · by_contra haNotX
      have hinf : (S ∩ a.val).Infinite := by
        refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
        obtain ⟨p, ⟨m, hmn, hmstem, hma⟩, hpG⟩ :=
          hG (D_meet a (n + 1)) (.inr ⟨⟨⟨a, haNotX⟩, n + 1⟩, rfl⟩)
        exact ⟨m, ⟨Set.mem_biUnion hpG hmstem, hma⟩, Nat.lt_of_succ_le hmn⟩
      exact hinf hfin
    · let ax : Xset := ⟨a.val, ⟨a, haX, rfl⟩⟩
      obtain ⟨p, hp_side, hpG⟩ := hG (D_restr ax) (.inl ⟨ax, rfl⟩)
      refine p.down.stem.finite_toSet.subset fun m ⟨hmS, hma⟩ ↦ ?_
      obtain ⟨q, hqG, hmq⟩ := Set.mem_iUnion₂.mp hmS
      obtain ⟨r, hrG, hrp, hrq⟩ := G.directed p hpG q hqG
      by_contra hmp
      exact hrp.2.2 ax hp_side m (hrq.1 hmq) hmp hma
  · have hfinA : A.Finite := by
      rw [← mk_set_lt_aleph0_iff]
      have hlt : Cardinal.lift.{u, 0} #A < Cardinal.lift.{u, 0} ℵ₀ := by
        rw [Cardinal.lift_aleph0]
        exact hcard.trans_lt (not_le.mp hκ)
      exact Cardinal.lift_lt.mp hlt
    have : Finite A := hfinA.to_subtype
    let S : Set ℕ := ⋃ a ∈ Xᶜ, a.val \ ⋃ b ∈ X, b.val
    refine ⟨S, fun a ↦ ⟨fun hfin ↦ ?_, fun haX ↦ ?_⟩⟩
    · by_contra haNotX
      have hsub : a.val \ (⋃ b ∈ X, a.val ∩ b.val) ⊆ S ∩ a.val := fun n ⟨hna, hnnot⟩ ↦
        ⟨Set.mem_biUnion haNotX ⟨hna, fun hnb ↦ by
          obtain ⟨b, hbX, hnb'⟩ := Set.mem_iUnion₂.mp hnb
          exact hnnot (Set.mem_biUnion hbX ⟨hna, hnb'⟩)⟩, hna⟩
      have hfinInter : (⋃ b ∈ X, a.val ∩ b.val).Finite :=
        (Set.toFinite X).biUnion fun b hbX ↦ hAD.2 a.property b.property fun hEq ↦ haNotX
            (Subtype.ext hEq ▸ hbX)
      exact ((hAD.1 a.val a.property).sdiff hfinInter).mono hsub hfin
    · have hemp : S ∩ a.val = ∅ := by
        ext n
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hnS hna
        obtain ⟨b, _, _, hnot⟩ := Set.mem_iUnion₂.mp hnS
        exact hnot (Set.mem_biUnion haX hna)
      rw [hemp]
      exact Set.finite_empty

/-- Construction (under standard Lean axioms) of a continuum-sized almost-disjoint family of
infinite subsets of `ℕ`
using encoded finite prefixes of binary sequences `ℕ → Bool`. -/
theorem exists_continuum_almostDisjointFamily :
    ∃ A : Set (Set ℕ), IsAlmostDisjointFamily A ∧ #A = 𝔠 := by
  let branch (f : ℕ → Bool) : Set ℕ :=
    Set.range fun n : ℕ ↦ Encodable.encode (List.ofFn fun i : Fin n ↦ f i)
  have hbranch_inf : ∀ f : ℕ → Bool, (branch f).Infinite := fun f ↦ by
    refine Set.infinite_range_of_injective fun m n h ↦ ?_
    have hlist := Encodable.encode_injective h
    simpa using congrArg List.length hlist
  have hbranch_ad : ∀ {f g : ℕ → Bool}, f ≠ g → (branch f ∩ branch g).Finite := by
    intro f g hfg
    have hex : ∃ k : ℕ, f k ≠ g k := by
      by_contra! hall
      exact hfg (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine ((Finset.range (k + 1)).image
      (fun n : ℕ ↦ Encodable.encode (List.ofFn fun i : Fin n ↦ f i))).finite_toSet.subset ?_
    rintro x ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
    have hlist : List.ofFn (fun i : Fin n ↦ g i) = List.ofFn (fun i : Fin m ↦ f i) :=
      Encodable.encode_injective hn
    have hmn : n = m := by simpa using congrArg List.length hlist
    subst hmn
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩)
    by_contra hge
    have hkn : k < n := Nat.lt_of_succ_le (not_lt.mp hge)
    have hget := congrArg (fun l : List Bool ↦ l[k]?) hlist
    simp [hkn] at hget
    exact hk hget.symm
  have hbranch_inj : Function.Injective branch := by
    intro f g hEq
    by_contra hne
    have hfin : (branch f).Finite := by simpa [hEq] using hbranch_ad hne
    exact hbranch_inf f hfin
  refine ⟨Set.range branch, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨f, rfl⟩; exact hbranch_inf f
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
    exact hbranch_ad fun h ↦ hne (congrArg branch h)
  · rw [Cardinal.mk_range_eq _ hbranch_inj, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]

end AlmostDisjointCoding

end Forcing

namespace Cardinal

/-- **Solovay's Cardinal Exponentiation Theorem under `MA(κ)`**: if `Cardinal.MartinsAxiom κ`
holds, then `2 ^ lam = 𝔠` for every infinite cardinal `lam` with `ℵ₀ ≤ lam ≤ κ`. -/
theorem MartinsAxiom.two_power_eq_continuum {κ : Cardinal.{u}}
    (hMA : MartinsAxiom.{u} κ) {lam : Cardinal.{u}} (hω : ℵ₀ ≤ lam) (hlam : lam ≤ κ) :
    (2 : Cardinal.{u}) ^ lam = 𝔠 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒜, hAD, h𝒜card⟩ := Forcing.exists_continuum_almostDisjointFamily
    have hlam_lt : lam < 𝔠 := hlam.trans_lt hMA.lt_continuum
    have hlam_le : lam ≤ #(Set.univ : Set (ULift.{u} 𝒜)) := by
      rw [Cardinal.mk_univ, Cardinal.mk_uLift, h𝒜card, Cardinal.lift_continuum]
      exact hlam_lt.le
    obtain ⟨B, _, hBcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hlam_le
    let A : Set (Set ℕ) := (fun x : ULift.{u} 𝒜 ↦ x.down.val) '' B
    have hinj : Function.Injective (fun x : ULift.{u} 𝒜 ↦ x.down.val) :=
      fun _ _ h ↦ ULift.down_injective (Subtype.ext h)
    have hA_sub : A ⊆ 𝒜 := by
      rintro _ ⟨x, _, rfl⟩; exact x.down.property
    have hA_ad : Forcing.IsAlmostDisjointFamily A :=
      ⟨fun a ha ↦ hAD.1 a (hA_sub ha), hAD.2.mono hA_sub⟩
    have hA_card : Cardinal.lift.{u, 0} #A = lam := by
      rw [← hBcard]
      exact (Cardinal.lift_mk_eq'.mpr ⟨(Equiv.Set.image _ B hinj).symm⟩).trans (by simp)
    have hMA_A : ∀ X : Set A, ∃ S : Set ℕ, ∀ a : A, (S ∩ a.val).Finite ↔ a ∈ X :=
      fun X ↦ Forcing.exists_almostDisjoint_coding_of_martinsAxiom hMA hA_ad
        (hA_card.le.trans hlam) X
    choose code hcode using hMA_A
    have hcode_inj : Function.Injective code := by
      intro X Y hXY
      ext a
      rw [← hcode X a, hXY, hcode Y a]
    have hpow : (2 : Cardinal.{u}) ^ lam = Cardinal.lift.{u, 0} #(Set A) := by
      rw [Cardinal.mk_set, Cardinal.lift_power, Cardinal.lift_ofNat, hA_card]
    calc (2 : Cardinal.{u}) ^ lam
        = Cardinal.lift.{u, 0} #(Set A) := hpow
      _ ≤ Cardinal.lift.{u, 0} #(Set ℕ) :=
          Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective hcode_inj)
      _ = 𝔠 := by
          rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0, Cardinal.lift_continuum]
  · rw [← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_left two_ne_zero hω

/-- Under full Martin's Axiom `MA`, `2 ^ lam = 𝔠` for every infinite cardinal `lam < 𝔠`. -/
theorem MartinsAxiomFull.two_power_eq_continuum (hMA : MartinsAxiomFull.{u})
    {lam : Cardinal.{u}} (hω : ℵ₀ ≤ lam) (hlam : lam < 𝔠) :
    (2 : Cardinal.{u}) ^ lam = 𝔠 :=
  (Cardinal.martinsAxiomFull_iff.mp hMA lam hlam).two_power_eq_continuum hω le_rfl

end Cardinal

namespace Forcing

/-- Under `PFA`, `2 ^ ℵ₁ = 𝔠` (in ZFC via `PFA → MA(ℵ₁)` and Solovay almost-disjoint coding;
formalized under standard Lean axioms). -/
theorem ProperForcingAxiom.two_power_aleph_one_eq_continuum (hpfa : ProperForcingAxiom.{u}) :
    (2 : Cardinal.{u}) ^ (Cardinal.aleph 1 : Cardinal.{u}) = 𝔠 :=
  hpfa.martinsAxiom_aleph_one.two_power_eq_continuum
    (Cardinal.aleph0_le_aleph 1) le_rfl

/-- Under `MM`, `2 ^ ℵ₁ = 𝔠` (in ZFC via `MM → MA(ℵ₁)` and Solovay almost-disjoint coding;
formalized under standard Lean axioms). -/
theorem MartinsMaximum.two_power_aleph_one_eq_continuum (hmm : MartinsMaximum.{u}) :
    (2 : Cardinal.{u}) ^ (Cardinal.aleph 1 : Cardinal.{u}) = 𝔠 :=
  hmm.martinsAxiom_aleph_one.two_power_eq_continuum
    (Cardinal.aleph0_le_aleph 1) le_rfl

end Forcing

/-! ### 2. Set-Theoretic Trees, Suslin Trees, and Suslin's Hypothesis from `MA(ℵ₁)` -/

namespace Order

section SuslinTrees

/-- A partial order `(T, ≤)` is a *set-theoretic tree* if the set of strict predecessors
`Set.Iio t = {s : T | s < t}` of every node `t : T` is well-ordered by `<`. -/
def IsSetTheoreticTree (T : Type u) [PartialOrder T] : Prop :=
  ∀ t : T, IsWellOrder (Set.Iio t) (fun x y ↦ x.val < y.val)

theorem isSetTheoreticTree_def (T : Type u) [PartialOrder T] :
    IsSetTheoreticTree T = ∀ t : T, IsWellOrder (Set.Iio t) (fun x y ↦ x.val < y.val) := rfl

@[simp, grind =]
theorem isSetTheoreticTree_iff {T : Type u} [PartialOrder T] :
    IsSetTheoreticTree T ↔ ∀ t : T, IsWellOrder (Set.Iio t) (fun x y ↦ x.val < y.val) := Iff.rfl

/-- The height `ht(t)` of a node `t` in a set-theoretic tree `T`, defined as the order type of its
strict predecessors `Set.Iio t`. -/
noncomputable def treeHeight {T : Type u} [PartialOrder T] (hT : IsSetTheoreticTree T) (t : T) :
    Ordinal.{u} :=
  @Ordinal.type (Set.Iio t) (fun x y ↦ x.val < y.val) (hT t)

/-- In a set-theoretic tree, any two elements with a common upper bound are comparable. -/
theorem IsSetTheoreticTree.comparable_of_le_common {T : Type u} [PartialOrder T]
    (hT : IsSetTheoreticTree T) {x y z : T} (hxz : x ≤ z) (hyz : y ≤ z) : x ≤ y ∨ y ≤ x := by
  rcases eq_or_lt_of_le hxz with rfl | hxz'
  · exact .inr hyz
  · rcases eq_or_lt_of_le hyz with rfl | hyz'
    · exact .inl hxz
    · have : IsWellOrder (Set.Iio z) (fun a b ↦ a.val < b.val) := hT z
      rcases trichotomous_of (fun a b : Set.Iio z ↦ a.val < b.val) ⟨x, hxz'⟩ ⟨y, hyz'⟩ with
        hlt | hEq | hgt
      · exact .inl hlt.le
      · exact .inl (congrArg Subtype.val hEq).le
      · exact .inr hgt.le

/-- `treeHeight` is strictly monotone along `<` in a set-theoretic tree. -/
theorem IsSetTheoreticTree.treeHeight_lt_of_lt {T : Type u} [PartialOrder T]
    (hT : IsSetTheoreticTree T) {s t : T} (hst : s < t) :
    treeHeight hT s < treeHeight hT t := by
  have : IsWellOrder (Set.Iio s) (fun x y ↦ x.val < y.val) := hT s
  have : IsWellOrder (Set.Iio t) (fun x y ↦ x.val < y.val) := hT t
  let f : PrincipalSeg (fun x y : Set.Iio s ↦ x.val < y.val)
      (fun x y : Set.Iio t ↦ x.val < y.val) :=
    { toFun := fun x ↦ ⟨x.val, x.property.trans hst⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl
      top := ⟨s, hst⟩
      mem_range_iff_rel' := fun b ↦
        ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hb ↦ ⟨⟨b.val, hb⟩, rfl⟩⟩ }
  exact f.ordinal_type_lt

/-- A subset `A : Set T` of a partial order is a *tree antichain* if distinct elements of `A` are
incomparable. -/
def IsTreeAntichain {T : Type u} [PartialOrder T] (A : Set T) : Prop :=
  IsAntichain (· ≤ ·) A

theorem isTreeAntichain_def {T : Type u} [PartialOrder T] (A : Set T) :
    IsTreeAntichain A = IsAntichain (· ≤ ·) A := rfl

@[simp, grind =]
theorem isTreeAntichain_iff {T : Type u} [PartialOrder T] {A : Set T} :
    IsTreeAntichain A ↔ IsAntichain (· ≤ ·) A := Iff.rfl

/-- A subset `C : Set T` of a partial order is a *tree chain* if any two elements of `C` are
comparable. -/
def IsTreeChain {T : Type u} [PartialOrder T] (C : Set T) : Prop :=
  IsChain (· ≤ ·) C

theorem isTreeChain_def {T : Type u} [PartialOrder T] (C : Set T) :
    IsTreeChain C = IsChain (· ≤ ·) C := rfl

@[simp, grind =]
theorem isTreeChain_iff {T : Type u} [PartialOrder T] {C : Set T} :
    IsTreeChain C ↔ IsChain (· ≤ ·) C := Iff.rfl

/-- A partial order `T` is a **Suslin tree** if it is an uncountable set-theoretic tree in which
every chain is countable and every antichain is countable. -/
def IsSuslinTree (T : Type u) [PartialOrder T] : Prop :=
  IsSetTheoreticTree T ∧ Cardinal.aleph 1 ≤ #T ∧
    (∀ C : Set T, IsTreeChain C → C.Countable) ∧
    (∀ A : Set T, IsTreeAntichain A → A.Countable)

theorem isSuslinTree_def (T : Type u) [PartialOrder T] :
    IsSuslinTree T =
      (IsSetTheoreticTree T ∧ Cardinal.aleph 1 ≤ #T ∧
        (∀ C : Set T, IsTreeChain C → C.Countable) ∧
        (∀ A : Set T, IsTreeAntichain A → A.Countable)) := rfl

@[simp, grind =]
theorem isSuslinTree_iff {T : Type u} [PartialOrder T] :
    IsSuslinTree T ↔
      IsSetTheoreticTree T ∧ Cardinal.aleph 1 ≤ #T ∧
        (∀ C : Set T, IsTreeChain C → C.Countable) ∧
        (∀ A : Set T, IsTreeAntichain A → A.Countable) := Iff.rfl

/-- **Suslin's Hypothesis** (`SH`): there exists no Suslin tree. This is a ZFC-independent
proposition and is strictly kept as a `Prop` hypothesis. -/
def SuslinHypothesis : Prop :=
  ∀ (T : Type u) [PartialOrder T], ¬ IsSuslinTree T

theorem suslinHypothesis_def :
    SuslinHypothesis.{u} = ∀ (T : Type u) [PartialOrder T], ¬ IsSuslinTree T := rfl

@[simp, grind =]
theorem suslinHypothesis_iff :
    SuslinHypothesis.{u} ↔ ∀ (T : Type u) [PartialOrder T], ¬ IsSuslinTree T := Iff.rfl

/-- Every level `{t : T | treeHeight hT t = α}` of a set-theoretic tree is a tree antichain. -/
theorem IsSetTheoreticTree.isTreeAntichain_level {T : Type u} [PartialOrder T]
    (hT : IsSetTheoreticTree T) (α : Ordinal.{u}) :
    IsTreeAntichain {t : T | treeHeight hT t = α} := by
  intro x hx y hy hxy hle
  have hlt : x < y := lt_of_le_of_ne hle hxy
  have hht := hT.treeHeight_lt_of_lt hlt
  rw [hx, hy] at hht
  exact lt_irrefl α hht

/-- Every nonempty subset `S` of a set-theoretic tree contains a minimal element below any given
`u ∈ S`. -/
theorem IsSetTheoreticTree.exists_minimal_le {T : Type u} [PartialOrder T]
    (hT : IsSetTheoreticTree T) {S : Set T} {u : T} (hu : u ∈ S) :
    ∃ m ∈ S, m ≤ u ∧ ∀ v ∈ S, ¬ v < m := by
  by_cases hmin : ∀ v ∈ S, ¬ v < u
  · exact ⟨u, hu, le_rfl, hmin⟩
  · push Not at hmin
    have hwo : IsWellOrder (Set.Iio u) (fun x y ↦ x.val < y.val) := hT u
    let S' : Set (Set.Iio u) := {x | x.val ∈ S}
    obtain ⟨v₀, hv₀S, hv₀u⟩ := hmin
    have hne : S'.Nonempty := ⟨⟨v₀, hv₀u⟩, hv₀S⟩
    let m := WellFounded.min hwo.wf S' hne
    have hm_mem : m.val ∈ S := WellFounded.min_mem hwo.wf S' hne
    refine ⟨m.val, hm_mem, m.property.le, fun v hv hvm ↦ ?_⟩
    exact WellFounded.not_lt_min hwo.wf S' (x := ⟨v, hvm.trans m.property⟩) hv hvm

/-- **Martin's Axiom `MA(ℵ₁)` implies Suslin's Hypothesis** (Solovay–Tennenbaum, in Lean with
standard axioms). -/
theorem suslinHypothesis_of_martinsAxiom_aleph_one
    (hMA : Cardinal.MartinsAxiom.{u} (Cardinal.aleph 1)) :
    SuslinHypothesis.{u} := by
  classical
  intro T _ ⟨hT, hTcard, hchain, hanti⟩
  let Pruned : Set T := {t : T | ¬ {s : T | t ≤ s}.Countable}
  have hT_unc : ¬ (Set.univ : Set T).Countable := by
    intro hcnt
    have hle : #T ≤ ℵ₀ := by
      simpa using Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hcnt)
    exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph_one.trans_le hTcard)
  have hPruned_ne : Pruned.Nonempty := by
    by_contra! hEmpty
    have hall : ∀ t : T, {s : T | t ≤ s}.Countable := fun t ↦ by
      by_contra hunc
      exact Set.notMem_empty t (hEmpty ▸ hunc)
    let MinT : Set T := {m : T | ∀ v : T, ¬ v < m}
    have hMin_anti : IsTreeAntichain MinT := fun x hx y hy hxy hle ↦
      hy x (lt_of_le_of_ne hle hxy)
    have hMin_cnt : MinT.Countable := hanti MinT hMin_anti
    have huniv : (Set.univ : Set T) ⊆ ⋃ m ∈ MinT, {s : T | m ≤ s} := fun u _ ↦ by
      obtain ⟨m, _, hmu, hmin⟩ := hT.exists_minimal_le (S := Set.univ) (Set.mem_univ u)
      exact Set.mem_biUnion (fun v hv ↦ hmin v (Set.mem_univ v) hv) hmu
    exact hT_unc ((hMin_cnt.biUnion fun m _ ↦ hall m).mono huniv)
  let P := OrderDual Pruned
  have : Nonempty P := ⟨OrderDual.toDual ⟨hPruned_ne.some, hPruned_ne.some_mem⟩⟩
  have hccc : HasCountableChainCondition P := by
    refine ⟨fun A hA ↦ ?_⟩
    let img : Set T := (fun p : P ↦ (OrderDual.ofDual p).val) '' A
    have hinj : Function.Injective (fun p : P ↦ (OrderDual.ofDual p).val) :=
      fun p q h ↦ OrderDual.ofDual.injective (Subtype.ext h)
    have himg_anti : IsTreeAntichain img := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne hle
      have hpq : p ≠ q := fun h ↦ hne (congrArg (fun z : P ↦ (OrderDual.ofDual z).val) h)
      have hcomp : Compatible p q := compatible_iff.mpr ⟨q, hle, le_rfl⟩
      exact incompatible_iff.mp (isForcingAntichain_iff.mp hA hp hq hpq) hcomp
    exact Set.countable_of_injective_of_countable_image hinj.injOn (hanti img himg_anti)
  -- Index dense sets by `(Cardinal.aleph 1 : Cardinal.{u}).ord.ToType : Type u`.
  let toOrd (i : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) : Ordinal.{u} :=
    ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm i).val
  have htoOrd_lt (i : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
      toOrd i < Ordinal.omega 1 := by
    simpa [Ordinal.omega] using
      ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm i).property
  let D (i : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) : Set P :=
    {p | toOrd i ≤ treeHeight hT (OrderDual.ofDual p).val}
  have hdense : ∀ i : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType, IsDenseSet (D i) := by
    intro i
    rw [isDenseSet_iff]
    intro p
    let t : T := (OrderDual.ofDual p).val
    have ht_unc : ¬ {s : T | t ≤ s}.Countable := (OrderDual.ofDual p).property
    have hlow_cnt : {s : T | treeHeight hT s < toOrd i}.Countable := by
      have hsub : {s : T | treeHeight hT s < toOrd i} ⊆
          ⋃ β : (toOrd i).ToType,
            {s : T | treeHeight hT s = ((Ordinal.ToType.mk (o := toOrd i)).symm β).val} :=
        fun s hs ↦ Set.mem_iUnion.mpr
          ⟨Ordinal.ToType.mk ⟨treeHeight hT s, hs⟩, by simp⟩
      have hα_cnt : Countable (toOrd i).ToType := by
        rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
        have hlt : (toOrd i).card < Cardinal.aleph 1 :=
          Cardinal.lt_ord.mp (by simpa [Cardinal.ord_aleph] using htoOrd_lt i)
        exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hlt)
      exact (Set.countable_iUnion fun β ↦ hanti _ (hT.isTreeAntichain_level _)).mono hsub
    let U : Set T := {s : T | t ≤ s ∧ toOrd i ≤ treeHeight hT s}
    have hU_unc : ¬ U.Countable := fun hUcnt ↦ by
      have hsub : {s : T | t ≤ s} ⊆ U ∪ {s : T | treeHeight hT s < toOrd i} := fun s hs ↦ by
        rcases le_or_gt (toOrd i) (treeHeight hT s) with hge | hlt
        · exact .inl ⟨hs, hge⟩
        · exact .inr hlt
      exact ht_unc ((hUcnt.union hlow_cnt).mono hsub)
    let M : Set T := {m ∈ U | ∀ v ∈ U, ¬ v < m}
    have hM_anti : IsTreeAntichain M := fun x hx y hy hxy hle ↦
      hy.2 x hx.1 (lt_of_le_of_ne hle hxy)
    have hM_cnt : M.Countable := hanti M hM_anti
    have hU_sub : U ⊆ ⋃ m ∈ M, {s : T | m ≤ s} := fun u hu ↦ by
      obtain ⟨m, hmU, hmu, hmin⟩ := hT.exists_minimal_le hu
      exact Set.mem_biUnion ⟨hmU, hmin⟩ hmu
    have hex : ∃ m ∈ M, ¬ {s : T | m ≤ s}.Countable := by
      by_contra! hall
      exact hU_unc ((hM_cnt.biUnion hall).mono hU_sub)
    obtain ⟨m, hmM, hm_unc⟩ := hex
    exact ⟨OrderDual.toDual ⟨m, hm_unc⟩, hmM.1.2, hmM.1.1⟩
  let 𝒟 : Set (Set P) := Set.range D
  have h𝒟_card : #𝒟 ≤ Cardinal.aleph 1 := by
    calc #𝒟 ≤ #((Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) := Cardinal.mk_range_le
      _ = Cardinal.aleph 1 := by rw [Cardinal.mk_ord_toType]
  obtain ⟨G, hG⟩ := (Cardinal.martinsAxiom_iff.mp hMA) P hccc 𝒟
    (by rintro _ ⟨i, rfl⟩; exact hdense i) h𝒟_card
  let C : Set T := (fun p : P ↦ (OrderDual.ofDual p).val) '' (G : Set P)
  have hC_chain : IsTreeChain C := by
    rintro _ ⟨p, hpG, rfl⟩ _ ⟨q, hqG, rfl⟩ _
    obtain ⟨r, _, hrp, hrq⟩ := G.directed p hpG q hqG
    exact hT.comparable_of_le_common hrp hrq
  have hC_cnt : C.Countable := hchain C hC_chain
  have hht_lt : ∀ x ∈ C, treeHeight hT x < Ordinal.omega 1 := fun x _ ↦ by
    by_contra hge
    have hle : Ordinal.omega 1 ≤ treeHeight hT x := not_lt.mp hge
    have hIio_chain : IsTreeChain (Set.Iio x) := fun a ha b hb _ ↦
      hT.comparable_of_le_common ha.le hb.le
    have hIio_cnt : (Set.Iio x).Countable := hchain _ hIio_chain
    have hmk_le : #(Set.Iio x) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr hIio_cnt
    have hmk_eq : #(Set.Iio x) = (treeHeight hT x).card := by
      have : IsWellOrder (Set.Iio x) (fun a b ↦ a.val < b.val) := hT x
      simp [treeHeight]
    have haleph1_le : Cardinal.aleph 1 ≤ #(Set.Iio x) := by
      rw [hmk_eq]
      calc Cardinal.aleph 1 = (Ordinal.omega 1).card := by rw [Ordinal.card_omega]
        _ ≤ (treeHeight hT x).card := Ordinal.card_le_card hle
    exact not_lt_of_ge (haleph1_le.trans hmk_le) Cardinal.aleph0_lt_aleph_one
  let heights : C → Ordinal.{u} := fun x ↦ treeHeight hT x.val + 1
  have hC_ne : Nonempty C :=
    let ⟨p, hpG⟩ := G.nonempty
    ⟨⟨(OrderDual.ofDual p).val, p, hpG, rfl⟩⟩
  have hbound : (⨆ x : C, heights x) < Ordinal.omega 1 := by
    rw [← Cardinal.ord_aleph]
    have hlt_all : ∀ x : C, heights x < (Cardinal.aleph 1 : Cardinal.{u}).ord := fun x ↦
      (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).add_one_lt
        (by simpa [Cardinal.ord_aleph] using hht_lt x.val x.property)
    by_contra hge
    have hle : (Cardinal.aleph 1 : Cardinal.{u}).ord ≤ ⨆ x : C, heights x := not_lt.mp hge
    let S : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
      Set.range fun x : C ↦ Ordinal.ToType.mk ⟨heights x, hlt_all x⟩
    have hScof : IsCofinal S := fun y ↦ by
      have hy : toOrd y < ⨆ x : C, heights x :=
        lt_of_lt_of_le (by simpa [Cardinal.ord_aleph] using htoOrd_lt y) hle
      obtain ⟨x, hx⟩ := (lt_ciSup_iff Ordinal.bddAbove_of_small).mp hy
      refine ⟨Ordinal.ToType.mk ⟨heights x, hlt_all x⟩, ⟨x, rfl⟩, ?_⟩
      change toOrd y ≤ toOrd (Ordinal.ToType.mk ⟨heights x, hlt_all x⟩)
      simpa [toOrd] using hx.le
    have hcof_le : (Cardinal.aleph 1 : Cardinal.{u}).ord.cof ≤ #S := by
      simpa [Ordinal.cof_type] using Order.cof_le hScof
    have hS_le : #S ≤ ℵ₀ :=
      (Cardinal.mk_range_le).trans (Cardinal.le_aleph0_iff_set_countable.mpr hC_cnt)
    rw [Cardinal.isRegular_aleph_one.cof_ord] at hcof_le
    exact not_lt_of_ge (hcof_le.trans hS_le) Cardinal.aleph0_lt_aleph_one
  let i₀ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
    Ordinal.ToType.mk ⟨⨆ x : C, heights x, by simpa [Cardinal.ord_aleph] using hbound⟩
  obtain ⟨p, hp_ht, hpG⟩ := hG (D i₀) ⟨i₀, rfl⟩
  have hxC : (OrderDual.ofDual p).val ∈ C := ⟨p, hpG, rfl⟩
  have hp_ht' : (⨆ x : C, heights x) ≤ treeHeight hT (OrderDual.ofDual p).val := by
    simpa [D, i₀, toOrd] using hp_ht
  have hle_sup : treeHeight hT (OrderDual.ofDual p).val + 1 ≤ ⨆ x : C, heights x :=
    le_ciSup (f := heights) Ordinal.bddAbove_of_small ⟨(OrderDual.ofDual p).val, hxC⟩
  exact not_lt_of_ge (hle_sup.trans hp_ht') (lt_add_one _)

/-- Under `PFA`, Suslin's Hypothesis holds (under standard Lean axioms). -/
theorem suslinHypothesis_of_properForcingAxiom (hpfa : Forcing.ProperForcingAxiom.{u}) :
    SuslinHypothesis.{u} :=
  suslinHypothesis_of_martinsAxiom_aleph_one hpfa.martinsAxiom_aleph_one

/-- Under `MM`, Suslin's Hypothesis holds (under standard Lean axioms). -/
theorem suslinHypothesis_of_martinsMaximum (hmm : Forcing.MartinsMaximum.{u}) :
    SuslinHypothesis.{u} :=
  suslinHypothesis_of_martinsAxiom_aleph_one hmm.martinsAxiom_aleph_one

/-- Concrete `[Nontrivial]` witness: `ULift.{u} ℕ` is a nontrivial set-theoretic tree that is not
a Suslin tree (failing uncountability). -/
theorem nontrivial_isSetTheoreticTree_and_not_isSuslinTree :
    Nontrivial (ULift.{u} ℕ) ∧ IsSetTheoreticTree (ULift.{u} ℕ) ∧
      ¬ IsSuslinTree (ULift.{u} ℕ) := by
  refine ⟨⟨⟨ULift.up 0, ULift.up 1, by simp⟩⟩, fun t ↦ ?_, fun h ↦ ?_⟩
  · exact inferInstanceAs (IsWellOrder (Set.Iio t) (· < ·))
  · have hle : #(ULift.{u} ℕ) ≤ ℵ₀ := by simp
    exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph_one.trans_le h.2.1)

end SuslinTrees

end Order
