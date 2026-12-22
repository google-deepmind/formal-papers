module

public import PaperLib.Order.Lattice.CongruenceQuotient

import PaperLib.Order.Lattice.ModularIntervalLength

/-!
# Bounded Sublattices, Congruence Boolean Algebras, and Product Meet-Primality

This module develops bounded ($01$-)sublattices and prime ideal pullbacks along bounded lattice
homomorphisms, relatively complemented lattices (`IsRelativelyComplemented`), Dilworth's theorem
(`LatticeCon.booleanAlgebraOfRelativelyComplemented`) and the Grätzer–Schmidt theorem for modular
lattices of finite chain length (`LatticeCon.booleanAlgebraOfWellFoundedModular`,
`LatticeCon.booleanAlgebraOfFiniteModular`) equipping `LatticeCon L` with a complete Boolean algebra
structure, and the disjoint-sum decomposition of meet-prime elements across binary Cartesian product
order isomorphisms (`OrderIso.infPrimeSumEquiv`). It also re-exports
`PaperLib.Order.Lattice.CongruenceQuotient`.

## Main declarations

- `BoundedSublattice`, `BoundedSublattice.subtypeBoundedHom`, `BoundedSublattice.restrictCon`,
  `BoundedSublattice.restrictConInfHom`: bounded ($01$-)sublattices of a bounded lattice, canonical
  bounded inclusion homomorphisms, and congruence restriction.
- `BoundedLatticeHom.comapPrimeIdeal`, `BoundedLatticeHom.isPrime_ker_to_bool`: prime-ideal
  pullbacks along bounded lattice homomorphisms and primality of kernels of two-valued bounded
  lattice homomorphisms.
- `IsRelativelyComplemented`, `BooleanAlgebra.isRelativelyComplemented`,
  `ModularLattice.isRelativelyComplemented_of_complemented`: relatively complemented lattices and
  their Boolean and complemented modular instances.
- `LatticeCon.complementedLattice_of_isRelativelyComplemented`,
  `LatticeCon.booleanAlgebraOfRelativelyComplemented`,
  `LatticeCon.complementedLattice_of_wellFounded_isModularLattice`,
  `LatticeCon.booleanAlgebraOfWellFoundedModular`,
  `LatticeCon.booleanAlgebraOfWellFoundedModular_sdiff`,
  `LatticeCon.booleanAlgebraOfFiniteModular`: Dilworth and Grätzer–Schmidt complete Boolean algebra
  theorems for `LatticeCon L`.
- `OrderIso.infPrime_iff`, `Prod.infPrime_iff`, `OrderIso.infPrimeSumEquiv`: meet-primality in
  binary Cartesian products and the induced disjoint-sum bijection across product order
  isomorphisms.

## References

* Patrick Cégielski, Irène Guessarian, *Preorder Preservation versus Congruence Preservation*,
  arXiv:2608.22424 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BoundedSublattices

/-- A bounded ($01$-)sublattice of a bounded lattice `L` is a `Sublattice` containing `⊥` and
`⊤`. -/
structure BoundedSublattice (L : Type*) [Lattice L] [BoundedOrder L] extends Sublattice L where
  /-- Membership of `⊥` in the carrier. -/
  bot_mem' : (⊥ : L) ∈ carrier
  /-- Membership of `⊤` in the carrier. -/
  top_mem' : (⊤ : L) ∈ carrier

namespace BoundedSublattice

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- `SetLike` coercion of a `BoundedSublattice` to its carrier set. -/
instance instSetLike : SetLike (BoundedSublattice L) L where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

/-- Two bounded sublattices of `L` are equal if they have the same elements. -/
@[ext]
lemma ext {S T : BoundedSublattice L} (h : ∀ x : L, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- Membership in `BoundedSublattice.mk s hbot htop` coincides with membership in `s`. -/
@[simp, grind =]
lemma mem_mk (s : Sublattice L) (hbot : (⊥ : L) ∈ s.carrier) (htop : (⊤ : L) ∈ s.carrier)
    (x : L) : x ∈ BoundedSublattice.mk s hbot htop ↔ x ∈ s := Iff.rfl

/-- The underlying set of `S.toSublattice` equals the carrier set of `S`. -/
@[simp, grind =]
lemma coe_toSublattice (S : BoundedSublattice L) :
    (S.toSublattice : Set L) = (S : Set L) := rfl

/-- Membership in `S.toSublattice` coincides with membership in `S`. -/
@[simp, grind =]
lemma mem_toSublattice (S : BoundedSublattice L) (x : L) :
    x ∈ S.toSublattice ↔ x ∈ S :=
  Set.ext_iff.mp (coe_toSublattice S) x

/-- Every `BoundedSublattice` contains `⊥`. -/
@[simp]
lemma bot_mem (S : BoundedSublattice L) : (⊥ : L) ∈ S := S.bot_mem'

/-- Every `BoundedSublattice` contains `⊤`. -/
@[simp]
lemma top_mem (S : BoundedSublattice L) : (⊤ : L) ∈ S := S.top_mem'

/-- A `BoundedSublattice` is closed under binary joins. -/
lemma sup_mem {S : BoundedSublattice L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S :=
  (S.mem_toSublattice _).mp (S.toSublattice.sup_mem ((S.mem_toSublattice _).mpr ha)
    ((S.mem_toSublattice _).mpr hb))

/-- A `BoundedSublattice` is closed under binary meets. -/
lemma inf_mem {S : BoundedSublattice L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S := by
  rcases S with ⟨s, hbot, htop⟩
  exact s.inf_mem ((mem_mk s hbot htop a).mp ha) ((mem_mk s hbot htop b).mp hb)

/-- The top bounded sublattice consisting of all elements of `L`. -/
instance instTop : Top (BoundedSublattice L) where
  top := ⟨⊤, trivial, trivial⟩

/-- The carrier set of the top bounded sublattice `⊤` is `Set.univ`. -/
@[simp]
lemma coe_top : ((⊤ : BoundedSublattice L) : Set L) = Set.univ := rfl

/-- Lattice structure inherited by a `BoundedSublattice`. -/
instance instLatticeCoe (S : BoundedSublattice L) : Lattice S :=
  S.toSublattice.instLatticeCoe

/-- Bounded order structure inherited by a `BoundedSublattice`. -/
instance instBoundedOrderCoe (S : BoundedSublattice L) : BoundedOrder S where
  bot := ⟨⊥, S.bot_mem⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le
  top := ⟨⊤, S.top_mem⟩
  le_top _ := Subtype.coe_le_coe.mp le_top

/-- Distributive lattice structure inherited by a `BoundedSublattice` of a distributive lattice. -/
instance instDistribLatticeCoe {D : Type*} [DistribLattice D] [BoundedOrder D]
    (S : BoundedSublattice D) : DistribLattice S :=
  S.toSublattice.instDistribLatticeCoe

/-- Canonical inclusion of a `BoundedSublattice` as a `BoundedLatticeHom`. -/
def subtypeBoundedHom (S : BoundedSublattice L) : BoundedLatticeHom S L where
  toFun := Subtype.val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Underlying function of `BoundedSublattice.subtypeBoundedHom` as `Subtype.val`. -/
lemma subtypeBoundedHom_def (S : BoundedSublattice L) :
    (S.subtypeBoundedHom : S → L) = Subtype.val := rfl

/-- Evaluation of `BoundedSublattice.subtypeBoundedHom` as subtype coercion. -/
@[simp, grind =]
lemma subtypeBoundedHom_apply (S : BoundedSublattice L) (x : S) :
    S.subtypeBoundedHom x = (x : L) :=
  congrFun (subtypeBoundedHom_def S) x

/-- Restriction of a `LatticeCon` to a `BoundedSublattice`. -/
def restrictCon (S : BoundedSublattice L) (θ : LatticeCon L) : LatticeCon S where
  r x y := θ x.val y.val
  iseqv := ⟨fun x ↦ θ.refl x.val, fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩
  inf h₁ h₂ := θ.inf h₁ h₂
  sup h₁ h₂ := θ.sup h₁ h₂

/-- Underlying relation of `BoundedSublattice.restrictCon`. -/
lemma restrictCon_def (S : BoundedSublattice L) (θ : LatticeCon L) :
    (S.restrictCon θ : S → S → Prop) = fun x y ↦ θ x.val y.val := rfl

/-- Relation criterion for `BoundedSublattice.restrictCon`. -/
@[simp, grind =]
lemma restrictCon_apply (S : BoundedSublattice L) (θ : LatticeCon L) (x y : S) :
    S.restrictCon θ x y ↔ θ x.val y.val :=
  of_eq (congrFun₂ (restrictCon_def S θ) x y)

/-- Restricting congruences (`BoundedSublattice.restrictCon`) defines an `InfHom` on
`LatticeCon`. -/
def restrictConInfHom (S : BoundedSublattice L) : InfHom (LatticeCon L) (LatticeCon S) where
  toFun := S.restrictCon
  map_inf' _ _ := rfl

/-- Underlying function of `BoundedSublattice.restrictConInfHom` as
`BoundedSublattice.restrictCon`. -/
lemma restrictConInfHom_def (S : BoundedSublattice L) :
    (S.restrictConInfHom : LatticeCon L → LatticeCon S) = S.restrictCon := rfl

/-- Evaluation of `BoundedSublattice.restrictConInfHom` as `BoundedSublattice.restrictCon`. -/
@[simp, grind =]
lemma restrictConInfHom_apply (S : BoundedSublattice L) (θ : LatticeCon L) :
    S.restrictConInfHom θ = S.restrictCon θ :=
  congrFun (restrictConInfHom_def S) θ

/-- `BoundedSublattice.restrictCon` preserves binary meets. -/
@[simp, grind =]
lemma restrictCon_inf (S : BoundedSublattice L) (α β : LatticeCon L) :
    S.restrictCon (α ⊓ β) = S.restrictCon α ⊓ S.restrictCon β := by
  rw [← restrictConInfHom_apply, map_inf, restrictConInfHom_apply, restrictConInfHom_apply]

/-- Non-vacuity witness: `Bool × Bool` admits a proper bounded sublattice (its diagonal). -/
theorem exists_nontrivial_boundedSublattice :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Nontrivial L),
      Nontrivial (BoundedSublattice L) := by
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, ⟨⟨?_, ⊤, ?_⟩⟩⟩
  · exact
      { carrier := {p : Bool × Bool | p.1 = p.2}
        supClosed' := fun _ (ha : _ = _) _ (hb : _ = _) ↦ congrArg₂ (· ⊔ ·) ha hb
        infClosed' := fun _ (ha : _ = _) _ (hb : _ = _) ↦ congrArg₂ (· ⊓ ·) ha hb
        bot_mem' := rfl
        top_mem' := rfl }
  · intro h
    have hmem : (false, true) ∈ ((⊤ : BoundedSublattice (Bool × Bool)) : Set (Bool × Bool)) := by
      simp
    rw [← h] at hmem
    exact Bool.false_ne_true hmem

end BoundedSublattice

namespace BoundedLatticeHom

/-- Pulling back a prime ideal along a `BoundedLatticeHom` produces a prime ideal. -/
def comapPrimeIdeal {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
    (f : BoundedLatticeHom L M) (I : Order.Ideal M) [hI : I.IsPrime] :
    {J : Order.Ideal L // J.IsPrime} :=
  ⟨{ carrier := f ⁻¹' I
     lower' := fun {_ _} hxy hx ↦ I.lower (OrderHomClass.mono f hxy) hx
     nonempty' := ⟨⊥, by rw [Set.mem_preimage, map_bot]; exact I.bot_mem⟩
     directed' := fun x hx y hy ↦
       ⟨x ⊔ y, by rw [Set.mem_preimage, map_sup]; exact Order.Ideal.sup_mem hx hy,
         le_sup_left, le_sup_right⟩ },
   @Order.Ideal.IsPrime.of_mem_or_mem L _ _
     (Order.Ideal.isProper_of_notMem (p := ⊤) fun (h : f ⊤ ∈ I) ↦
       hI.toIsProper.top_notMem (by rwa [map_top] at h))
     fun {x y} (hxy : f (x ⊓ y) ∈ I) ↦ hI.mem_or_mem (by rwa [map_inf] at hxy)⟩

/-- Carrier set of `BoundedLatticeHom.comapPrimeIdeal f I` as the preimage `f ⁻¹' I`. -/
lemma comapPrimeIdeal_def {L M : Type*} [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] (f : BoundedLatticeHom L M) (I : Order.Ideal M) [I.IsPrime] :
    ((f.comapPrimeIdeal I).val : Set L) = f ⁻¹' I := rfl

/-- Membership criterion for `BoundedLatticeHom.comapPrimeIdeal`. -/
@[simp, grind =]
lemma mem_comapPrimeIdeal_iff {L M : Type*} [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] (f : BoundedLatticeHom L M) (I : Order.Ideal M) [I.IsPrime]
    (x : L) : x ∈ (f.comapPrimeIdeal I).val ↔ f x ∈ I :=
  Set.ext_iff.mp (comapPrimeIdeal_def f I) x

/-- For any `BoundedLatticeHom` into `Bool`, its kernel (`LatticeCon.ker`) satisfies
`LatticeCon.IsPrime`. -/
theorem isPrime_ker_to_bool {L : Type*} [Lattice L] [BoundedOrder L]
    (f : BoundedLatticeHom L Bool) : (LatticeCon.ker f).IsPrime := by
  apply LatticeCon.IsCoatom.isPrime
  have hne_top : LatticeCon.ker f ≠ ⊤ := fun htop ↦ by
    have h01 : f ⊥ = f ⊤ := (LatticeCon.ext_iff.mp htop ⊥ ⊤).mpr trivial
    rw [map_bot, map_top] at h01
    exact Bool.false_ne_true h01
  refine ⟨hne_top, fun α hα ↦ ?_⟩
  obtain ⟨u, v, huv_α, huv_f⟩ : ∃ u v : L, α u v ∧ f u ≠ f v := by
    by_contra! hle
    exact hα.not_ge fun x y hxy ↦ hle x y hxy
  have hbt_α : α ⊥ ⊤ := by
    cases hfu : f u <;> cases hfv : f v
    · exact (huv_f (hfu.trans hfv.symm)).elim
    · have hu0 : α ⊥ u := hα.le ((map_bot f).trans hfu.symm)
      have hv1 : α v ⊤ := hα.le (hfv.trans (map_top f).symm)
      exact α.trans hu0 (α.trans huv_α hv1)
    · have hv0 : α ⊥ v := hα.le ((map_bot f).trans hfv.symm)
      have hu1 : α u ⊤ := hα.le (hfu.trans (map_top f).symm)
      exact α.trans hv0 (α.trans (α.symm huv_α) hu1)
    · exact (huv_f (hfu.trans hfv.symm)).elim
  ext x y
  simp only [LatticeCon.top_apply, iff_true]
  exact α.trans (by simpa using α.symm (α.inf hbt_α (α.refl x)))
    (by simpa using α.inf hbt_α (α.refl y))

end BoundedLatticeHom

end BoundedSublattices

section CongruenceBooleanAlgebras

/-- A lattice `L` is relatively complemented (`IsRelativelyComplemented`) if every closed interval
`[a, b]` in `L` is complemented, i.e., for all `a ≤ x ≤ b` there exists `y : L` with `a ≤ y ≤ b`,
`x ⊓ y = a`, and `x ⊔ y = b`. -/
def IsRelativelyComplemented (L : Type*) [Lattice L] : Prop :=
  ∀ ⦃a b x : L⦄, a ≤ x → x ≤ b → ∃ y : L, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b

/-- Explicit characterization of `IsRelativelyComplemented`. -/
@[simp, grind =]
theorem isRelativelyComplemented_iff (L : Type*) [Lattice L] :
    IsRelativelyComplemented L ↔
      ∀ ⦃a b x : L⦄, a ≤ x → x ≤ b → ∃ y : L, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b :=
  Iff.rfl

/-- Every Boolean algebra is relatively complemented (taking `y = a ⊔ (b ⊓ xᶜ)`). -/
theorem BooleanAlgebra.isRelativelyComplemented (B : Type*) [BooleanAlgebra B] :
    IsRelativelyComplemented B := by
  intro a b x hax hxb
  refine ⟨a ⊔ (b ⊓ xᶜ), le_sup_left, sup_le (hax.trans hxb) inf_le_left, ?_, ?_⟩
  · rw [inf_sup_left, inf_eq_right.mpr hax, ← inf_assoc, inf_comm x b, inf_assoc, inf_compl_eq_bot,
      inf_bot_eq, sup_bot_eq]
  · rw [← sup_assoc, sup_eq_left.mpr hax, sup_inf_left, sup_compl_eq_top, inf_top_eq,
      sup_eq_right.mpr hxb]

/-- Every complemented bounded modular lattice is relatively complemented. -/
theorem ModularLattice.isRelativelyComplemented_of_complemented (L : Type*) [Lattice L]
    [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L] :
    IsRelativelyComplemented L := by
  intro a b x hax hxb
  obtain ⟨y, hinf, hsup⟩ := IsModularLattice.exists_inf_eq_and_sup_eq hax hxb
  exact ⟨y, hinf ▸ inf_le_right, hsup ▸ le_sup_right, hinf, hsup⟩

/-- Non-vacuity witness: `Bool` satisfies `IsRelativelyComplemented`. -/
theorem exists_isRelativelyComplemented :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L), IsRelativelyComplemented L :=
  ⟨Bool, inferInstance, inferInstance, BooleanAlgebra.isRelativelyComplemented Bool⟩

/-- Non-tautology witness: `Fin 3` does not satisfy `IsRelativelyComplemented` (`1 ∈ [0, 2]` has no
relative complement). -/
theorem exists_not_isRelativelyComplemented :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L), ¬ IsRelativelyComplemented L := by
  refine ⟨Fin 3, inferInstance, inferInstance, fun h ↦ ?_⟩
  obtain ⟨y, _, _, hinf, hsup⟩ := h (a := (0 : Fin 3)) (x := 1) (b := 2) (by decide) (by decide)
  fin_cases y <;> simp_all [min_def, max_def]

namespace LatticeCon

private lemma closed_interval_of_step {L : Type*} [Lattice L] {r : L → L → Prop}
    (h₂ : ∀ ⦃x y : L⦄, r x y ↔ r (x ⊓ y) (x ⊔ y))
    (h₄ : ∀ ⦃x y t : L⦄, x ≤ y → r x y → r (x ⊓ t) (y ⊓ t) ∧ r (x ⊔ t) (y ⊔ t))
    (a b c d : L) (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d) (had : r a d) :
    r b c := by
  suffices r (b ⊓ c ⊓ (b ⊔ c)) (d ⊓ (b ⊔ c)) by
    simpa [h₂, inf_eq_right.mpr (sup_le hbd hcd)] using this
  apply (h₄ (inf_le_of_left_le hbd) _).1
  simpa [sup_eq_right.mpr (le_inf hab hac), sup_eq_left.mpr (inf_le_of_left_le hbd)] using
    ((h₄ (le_trans hab hbd) had).2 : r (a ⊔ b ⊓ c) (d ⊔ b ⊓ c))

private lemma transitive_of_step {L : Type*} [Lattice L] {r : L → L → Prop}
    (h₂ : ∀ ⦃x y : L⦄, r x y ↔ r (x ⊓ y) (x ⊔ y))
    (h₃ : ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → r x y → r y z → r x z)
    (h₄ : ∀ ⦃x y t : L⦄, x ≤ y → r x y → r (x ⊓ t) (y ⊓ t) ∧ r (x ⊔ t) (y ⊔ t))
    {x y z : L} (hxy : r x y) (hyz : r y z) : r x z :=
  closed_interval_of_step h₂ h₄ (x ⊓ y ⊓ z) _ _ (x ⊔ y ⊔ z)
    (by simp [inf_assoc, inf_le_left]) (by simp [sup_assoc, le_sup_left]) inf_le_right le_sup_right
    (h₃ (by simpa [inf_assoc] using inf_le_of_right_le inf_le_sup)
      (by simp [sup_assoc, le_sup_right])
      (h₃ (by simp [inf_assoc]) inf_le_sup
        (by
          suffices r (x ⊓ y ⊓ (y ⊓ z)) ((x ⊔ y) ⊓ (y ⊓ z)) by
            rw [inf_comm x, inf_assoc]
            simpa [inf_comm x, ← inf_inf_distrib_left] using this
          exact (h₄ inf_le_sup (h₂.mp hxy)).1)
        (h₂.mp hyz))
      (by
        simpa [sup_comm y x, sup_sup_distrib_left y x z, sup_assoc] using
          ((h₄ inf_le_sup (h₂.mp hxy)).2 : r (x ⊓ y ⊔ (y ⊔ z)) (x ⊔ y ⊔ (y ⊔ z)))))

private def ofStep {L : Type*} [Lattice L] (r : L → L → Prop) (hrefl : ∀ x : L, r x x)
    (h₂ : ∀ ⦃x y : L⦄, r x y ↔ r (x ⊓ y) (x ⊔ y))
    (h₃ : ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → r x y → r y z → r x z)
    (h₄ : ∀ ⦃x y t : L⦄, x ≤ y → r x y → r (x ⊓ t) (y ⊓ t) ∧ r (x ⊔ t) (y ⊔ t)) :
    LatticeCon L where
  r := r
  iseqv :=
    { refl := hrefl
      symm := fun h ↦ by simpa [h₂, inf_comm, sup_comm, ← h₂] using h
      trans := transitive_of_step h₂ h₃ h₄ }
  inf {w _ _ _} hrel₁ hrel₂ := by
    have hcomp {x y t : L} (hh : r x y) : r (x ⊓ t) (y ⊓ t) :=
      closed_interval_of_step h₂ h₄ ((x ⊓ y) ⊓ t) _ _ ((x ⊔ y) ⊓ t)
        (inf_le_inf_right _ inf_le_left) (inf_le_inf_right _ le_sup_left)
        (inf_le_inf_right _ inf_le_right) (inf_le_inf_right _ le_sup_right)
        (h₄ inf_le_sup (h₂.mp hh)).1
    exact transitive_of_step h₂ h₃ h₄ (by simpa [inf_comm w] using hcomp hrel₂) (hcomp hrel₁)
  sup {w _ _ _} hrel₁ hrel₂ := by
    have hcomp {x y t : L} (hh : r x y) : r (x ⊔ t) (y ⊔ t) :=
      closed_interval_of_step h₂ h₄ ((x ⊓ y) ⊔ t) _ _ ((x ⊔ y) ⊔ t)
        (sup_le_sup_right inf_le_left _) (sup_le_sup_right le_sup_left _)
        (sup_le_sup_right inf_le_right _) (sup_le_sup_right le_sup_right _)
        (h₄ inf_le_sup (h₂.mp hh)).2
    exact transitive_of_step h₂ h₃ h₄ (by simpa [sup_comm w] using hcomp hrel₂) (hcomp hrel₁)

private lemma ofStep_apply {L : Type*} [Lattice L] (r : L → L → Prop) (hrefl : ∀ x : L, r x x)
    (h₂ : ∀ ⦃x y : L⦄, r x y ↔ r (x ⊓ y) (x ⊔ y))
    (h₃ : ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → r x y → r y z → r x z)
    (h₄ : ∀ ⦃x y t : L⦄, x ≤ y → r x y → r (x ⊓ t) (y ⊓ t) ∧ r (x ⊔ t) (y ⊔ t))
    (x y : L) : ofStep r hrefl h₂ h₃ h₄ x y ↔ r x y := Iff.rfl

/-- Dilworth's theorem: if a bounded lattice `L` satisfies `IsRelativelyComplemented` and the
ascending chain condition `WellFoundedGT`, then `LatticeCon L` is a complemented lattice. -/
theorem complementedLattice_of_isRelativelyComplemented {L : Type*} [Lattice L] [BoundedOrder L]
    [WellFoundedGT L] (hrc : IsRelativelyComplemented L) :
    ComplementedLattice (LatticeCon L) := by
  refine ⟨fun α ↦ ?_⟩
  obtain ⟨m, hm_mem, hm_max⟩ := ‹WellFoundedGT L›.exists_maximal {x : L | α ⊥ x} ⟨⊥, α.refl ⊥⟩
  have hm : ∀ x : L, α ⊥ x ↔ x ≤ m := fun x ↦
    ⟨fun hx ↦ le_sup_right.trans (hm_max (by simpa using α.sup hm_mem hx) le_sup_left),
     fun hx ↦ by simpa [inf_eq_right.mpr hx] using α.inf hm_mem (α.refl x)⟩
  obtain ⟨c, _, _, hmc_inf, hmc_sup⟩ := hrc (bot_le : ⊥ ≤ m) (le_top : m ≤ ⊤)
  have hc_top : α c ⊤ := by simpa [hmc_sup] using α.sup hm_mem (α.refl c)
  have hinf_c : ∀ x : L, α (x ⊓ c) x := fun x ↦ by simpa using α.inf (α.refl x) hc_top
  have hα_iff : ∀ x y : L, α x y ↔ x ⊓ c = y ⊓ c := fun x y ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ α.trans (α.symm (hinf_c x)) (h ▸ hinf_c y)⟩
    have h'' : α ((x ⊓ c) ⊓ (y ⊓ c)) ((x ⊓ c) ⊔ (y ⊓ c)) :=
      α.r_inf_sup_iff.mpr (α.inf h (α.refl c))
    obtain ⟨z, _, hzc, hz_inf, hz_sup⟩ := hrc bot_le (inf_le_sup (a := x ⊓ c) (b := y ⊓ c))
    have hαz : α ⊥ z := by
      have h1 := α.inf h'' (α.refl z)
      rwa [hz_inf, inf_eq_right.mpr hzc] at h1
    have hz_bot : z = ⊥ := le_bot_iff.mp (hmc_inf ▸ le_inf ((hm z).mp hαz)
      (hzc.trans (sup_le inf_le_right inf_le_right)))
    have heq : (x ⊓ c) ⊓ (y ⊓ c) = (x ⊓ c) ⊔ (y ⊓ c) :=
      calc (x ⊓ c) ⊓ (y ⊓ c) = (x ⊓ c) ⊓ (y ⊓ c) ⊔ z := by rw [hz_bot, sup_bot_eq]
        _ = (x ⊓ c) ⊔ (y ⊓ c) := hz_sup
    exact le_antisymm (le_sup_left.trans (heq.symm.le.trans inf_le_right))
      (le_sup_right.trans (heq.symm.le.trans inf_le_left))
  have hc_uniq : ∀ d : L, m ⊓ d = ⊥ → m ⊔ d = ⊤ → d = c := fun d hmd_inf hmd_sup ↦ by
    have hd_top : α d ⊤ := by simpa [hmd_sup] using α.sup hm_mem (α.refl d)
    have hcd : d ⊓ c = c := by simpa using (hα_iff d ⊤).mp hd_top
    have hdc : c ≤ d := hcd ▸ inf_le_left
    obtain ⟨r, _, hrd, hr_inf, hr_sup⟩ := hrc (bot_le : ⊥ ≤ c) hdc
    have hαr : α ⊥ r := by
      have h1 := α.inf (α.trans hc_top (α.symm hd_top)) (α.refl r)
      rwa [hr_inf, inf_eq_right.mpr hrd] at h1
    have hr_bot : r = ⊥ := le_bot_iff.mp (hmd_inf ▸ le_inf ((hm r).mp hαr) hrd)
    calc d = c ⊔ r := hr_sup.symm
      _ = c := by rw [hr_bot, sup_bot_eq]
  have h_decomp : ∀ x : L, x = (x ⊓ m) ⊔ (x ⊓ c) := fun x ↦ by
    have hle : (x ⊓ m) ⊔ (x ⊓ c) ≤ x := sup_le inf_le_left inf_le_left
    obtain ⟨u, _, hux, hu_inf, hu_sup⟩ := hrc bot_le hle
    have hα_eq : α ((x ⊓ m) ⊔ (x ⊓ c)) x := by
      have h1 := α.sup (α.symm ((hm (x ⊓ m)).mpr inf_le_right)) (hinf_c x)
      rwa [bot_sup_eq] at h1
    have hαu : α ⊥ u := by
      have h1 := α.inf hα_eq (α.refl u)
      rwa [hu_inf, inf_eq_right.mpr hux] at h1
    have hu_bot : u = ⊥ := le_bot_iff.mp (hu_inf ▸ le_inf
      ((le_inf hux ((hm u).mp hαu)).trans le_sup_left) le_rfl)
    calc x = (x ⊓ m) ⊔ (x ⊓ c) ⊔ u := hu_sup.symm
      _ = (x ⊓ m) ⊔ (x ⊓ c) := by rw [hu_bot, sup_bot_eq]
  have hm_sup_c : ∀ a : L, a ≤ m → m ⊓ (a ⊔ c) = a := fun a ha ↦ by
    obtain ⟨d', had', _, hd'_inf, hd'_sup⟩ := hrc ha le_top
    obtain ⟨d, _, hdd', hd_inf, hd_sup⟩ := hrc bot_le had'
    have hmd_inf : m ⊓ d = ⊥ :=
      le_bot_iff.mp (hd_inf ▸ le_inf (hd'_inf ▸ inf_le_inf_left m hdd') inf_le_right)
    have hmd_sup : m ⊔ d = ⊤ := by
      calc m ⊔ d = (m ⊔ a) ⊔ d := by rw [sup_eq_left.mpr ha]
        _ = m ⊔ (a ⊔ d) := sup_assoc m a d
        _ = m ⊔ d' := by rw [hd_sup]
        _ = ⊤ := hd'_sup
    have hdc : d = c := hc_uniq d hmd_inf hmd_sup
    rw [← hdc, hd_sup, hd'_inf]
  have hm_sup : ∀ x y : L, (x ⊔ y) ⊓ m = (x ⊓ m) ⊔ (y ⊓ m) := fun x y ↦ by
    refine le_antisymm ?_
      (sup_le (inf_le_inf_right m le_sup_left) (inf_le_inf_right m le_sup_right))
    have ha_le : (x ⊓ m) ⊔ (y ⊓ m) ≤ m := sup_le inf_le_right inf_le_right
    have hxy_le : x ⊔ y ≤ ((x ⊓ m) ⊔ (y ⊓ m)) ⊔ c := by
      calc x ⊔ y = ((x ⊓ m) ⊔ (x ⊓ c)) ⊔ ((y ⊓ m) ⊔ (y ⊓ c)) := by
            rw [← h_decomp x, ← h_decomp y]
        _ ≤ ((x ⊓ m) ⊔ (y ⊓ m)) ⊔ c :=
            sup_le (sup_le (le_sup_left.trans le_sup_left) (inf_le_right.trans le_sup_right))
              (sup_le (le_sup_right.trans le_sup_left) (inf_le_right.trans le_sup_right))
    calc (x ⊔ y) ⊓ m ≤ (((x ⊓ m) ⊔ (y ⊓ m)) ⊔ c) ⊓ m := inf_le_inf_right m hxy_le
      _ = m ⊓ (((x ⊓ m) ⊔ (y ⊓ m)) ⊔ c) := inf_comm _ m
      _ = (x ⊓ m) ⊔ (y ⊓ m) := hm_sup_c _ ha_le
  let β : LatticeCon L :=
    { r := fun x y ↦ x ⊓ m = y ⊓ m
      iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
      inf := fun {w x y z} (h₁ : w ⊓ m = x ⊓ m) (h₂ : y ⊓ m = z ⊓ m) ↦ by
        calc (w ⊓ y) ⊓ m = (w ⊓ m) ⊓ (y ⊓ m) := by ac_rfl
          _ = (x ⊓ m) ⊓ (z ⊓ m) := by rw [h₁, h₂]
          _ = (x ⊓ z) ⊓ m := by ac_rfl
      sup := fun {w x y z} (h₁ : w ⊓ m = x ⊓ m) (h₂ : y ⊓ m = z ⊓ m) ↦ by
        rw [hm_sup, hm_sup, h₁, h₂] }
  refine ⟨β, disjoint_iff.mpr (LatticeCon.ext fun x y ↦
      ⟨fun ⟨hα, (hβ : x ⊓ m = y ⊓ m)⟩ ↦ ?_, fun h ↦ h ▸ ⟨α.refl x, rfl⟩⟩),
    codisjoint_iff.mpr (LatticeCon.ext fun x y ↦ iff_of_true ?_ trivial)⟩
  · change x = y
    rw [h_decomp x, h_decomp y, hβ, (hα_iff x y).mp hα]
  · let z := (x ⊓ m) ⊔ (y ⊓ c)
    have hxz : β x z := by
      change x ⊓ m = ((x ⊓ m) ⊔ (y ⊓ c)) ⊓ m
      rw [hm_sup, inf_assoc, inf_idem, inf_assoc, inf_comm c m, hmc_inf, inf_bot_eq, sup_bot_eq]
    have hzy : α z y := by
      have hα_z_yc : α z (y ⊓ c) := by
        have h1 := α.sup (α.symm ((hm (x ⊓ m)).mpr inf_le_right)) (α.refl (y ⊓ c))
        rwa [bot_sup_eq] at h1
      exact α.trans hα_z_yc (hinf_c y)
    exact (α ⊔ β).trans (le_sup_right (a := α) (b := β) hxz)
      (le_sup_left (a := α) (b := β) hzy)

private lemma top_le_sup_compl_of_complementedFrame {α : Type*} [Order.Frame α]
    (hcomp : ComplementedLattice α) (a : α) : ⊤ ≤ a ⊔ aᶜ := by
  obtain ⟨b, hb⟩ := @ComplementedLattice.exists_isCompl α _ _ hcomp a
  exact hb.codisjoint.top_le.trans
    (sup_le_sup_left (le_compl_iff_disjoint_left.mpr hb.disjoint) a)

private lemma himp_eq_of_complementedFrame {α : Type*} [Order.Frame α]
    (hcomp : ComplementedLattice α) (x y : α) : x ⇨ y = y ⊔ xᶜ :=
  le_antisymm
    (by
      have h1 : x ⇨ y ≤ (x ⇨ y) ⊓ (x ⊔ xᶜ) :=
        le_inf le_rfl (le_top.trans (top_le_sup_compl_of_complementedFrame hcomp x))
      rw [inf_sup_left] at h1
      exact h1.trans (sup_le ((inf_comm (x ⇨ y) x ▸ inf_himp_le).trans le_sup_left)
        (inf_le_right.trans le_sup_right)))
    (le_himp_iff.mpr <| by
      rw [inf_sup_right]
      exact sup_le inf_le_left (inf_comm xᶜ x ▸ (inf_compl_eq_bot (a := x)).le.trans bot_le))

/-- Dilworth's theorem (`CompleteBooleanAlgebra` form): for any bounded lattice `L` satisfying
`IsRelativelyComplemented` and `WellFoundedGT`, `LatticeCon L` forms a `CompleteBooleanAlgebra`. -/
@[instance_reducible]
noncomputable def booleanAlgebraOfRelativelyComplemented (L : Type*) [Lattice L]
    [BoundedOrder L] [WellFoundedGT L] (hrc : IsRelativelyComplemented L) :
    CompleteBooleanAlgebra (LatticeCon L) where
  sdiff x y := x ⊓ yᶜ
  inf_compl_le_bot x := (inf_compl_eq_bot (a := x)).le
  top_le_sup_compl x := by
    exact top_le_sup_compl_of_complementedFrame
      (complementedLattice_of_isRelativelyComplemented hrc) x
  le_sup_inf _ _ _ := le_sup_inf
  himp_eq x y := by
    exact himp_eq_of_complementedFrame (complementedLattice_of_isRelativelyComplemented hrc) x y
  sdiff_eq _ _ := rfl

/-- Underlying `sdiff` operation of `LatticeCon.booleanAlgebraOfRelativelyComplemented`. -/
lemma booleanAlgebraOfRelativelyComplemented_def (L : Type*) [Lattice L]
    [BoundedOrder L] [WellFoundedGT L] (hrc : IsRelativelyComplemented L) :
    (booleanAlgebraOfRelativelyComplemented L hrc).sdiff = fun x y ↦ x ⊓ yᶜ := rfl

/-- Relative complement operation of `LatticeCon.booleanAlgebraOfRelativelyComplemented`. -/
@[simp, grind =]
lemma booleanAlgebraOfRelativelyComplemented_sdiff (L : Type*) [Lattice L]
    [BoundedOrder L] [WellFoundedGT L] (hrc : IsRelativelyComplemented L)
    (x y : LatticeCon L) :
    (booleanAlgebraOfRelativelyComplemented L hrc).sdiff x y = x ⊓ yᶜ :=
  congrFun₂ (booleanAlgebraOfRelativelyComplemented_def L hrc) x y

/-- Grätzer–Schmidt theorem for modular lattices of finite chain length: if a modular lattice `L`
satisfies `WellFoundedLT` and `WellFoundedGT`, then `LatticeCon L` is a complemented lattice. -/
theorem complementedLattice_of_wellFounded_isModularLattice (L : Type*) [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] [IsModularLattice L] :
    ComplementedLattice (LatticeCon L) := by
  refine ⟨fun θ ↦ ?_⟩
  let R : L → L → Prop := fun x y ↦
    ∀ a b : L, x ⊓ y ≤ a → a ⋖ b → b ≤ x ⊔ y → ¬ θ a b
  have hrefl : ∀ x : L, R x x := fun x a b h₁ hcov h₂ _ ↦
    hcov.lt.not_ge ((h₂.trans (sup_idem x).le).trans ((inf_idem x).ge.trans h₁))
  have h₂ : ∀ ⦃x y : L⦄, R x y ↔ R (x ⊓ y) (x ⊔ y) := fun {x y} ↦ by
    simp only [R, inf_eq_left.mpr inf_le_sup, sup_eq_right.mpr inf_le_sup]
  have h₃ : ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → R x y → R y z → R x z := by
    intro x y z hxy hyz h₁ h₂ a b hxa hab hbz hθ
    rw [inf_eq_left.mpr (hxy.trans hyz)] at hxa
    rw [sup_eq_right.mpr (hxy.trans hyz)] at hbz
    rcases ModularLattice.sup_eq_or_covBy_of_covBy hab y with heq | hcov
    · have hb : b = a ⊔ (b ⊓ y) := by
        calc b = (a ⊔ y) ⊓ b := by rw [heq, inf_eq_right.mpr le_sup_left]
          _ = a ⊔ (y ⊓ b) := sup_inf_assoc_of_le y hab.le
          _ = a ⊔ (b ⊓ y) := by rw [inf_comm]
      have hcov' : a ⊓ y ⋖ b ⊓ y := by
        have hc : a ⊓ (b ⊓ y) ⋖ b ⊓ y := inf_covBy_of_covBy_sup_left (hb ▸ hab)
        rwa [← inf_assoc, inf_eq_left.mpr hab.le] at hc
      exact h₁ (a ⊓ y) (b ⊓ y)
        (by rw [inf_eq_left.mpr hxy]; exact le_inf hxa hxy) hcov'
        (by rw [sup_eq_right.mpr hxy]; exact inf_le_right)
        (θ.inf hθ (θ.refl y))
    · exact h₂ (a ⊔ y) (b ⊔ y)
        (by rw [inf_eq_left.mpr hyz]; exact le_sup_right) hcov
        (by rw [sup_eq_right.mpr hyz]; exact sup_le hbz hyz)
        (θ.sup hθ (θ.refl y))
  have h₄ : ∀ ⦃x y t : L⦄, x ≤ y → R x y → R (x ⊓ t) (y ⊓ t) ∧ R (x ⊔ t) (y ⊔ t) := by
    intro x y t hxy hr
    constructor
    · intro a b hxa hab hby hθ
      rw [inf_eq_left.mpr (inf_le_inf_right t hxy)] at hxa
      rw [sup_eq_right.mpr (inf_le_inf_right t hxy)] at hby
      have hne : a ⊔ x ≠ b ⊔ x := fun heq ↦ hab.ne <| by
        have hbx : x ⊓ b ≤ a := (inf_le_inf_left x (hby.trans inf_le_right)).trans hxa
        calc a = a ⊔ x ⊓ b := (sup_eq_left.mpr hbx).symm
          _ = (a ⊔ x) ⊓ b := (sup_inf_assoc_of_le x hab.le).symm
          _ = (b ⊔ x) ⊓ b := by rw [heq]
          _ = b := inf_eq_right.mpr le_sup_left
      exact hr (a ⊔ x) (b ⊔ x)
        (by rw [inf_eq_left.mpr hxy]; exact le_sup_right)
        ((ModularLattice.sup_eq_or_covBy_of_covBy hab x).resolve_left hne)
        (by rw [sup_eq_right.mpr hxy]; exact sup_le (hby.trans inf_le_left) hxy)
        (θ.sup hθ (θ.refl x))
    · intro a b hxa hab hby hθ
      rw [inf_eq_left.mpr (sup_le_sup_right hxy t)] at hxa
      rw [sup_eq_right.mpr (sup_le_sup_right hxy t)] at hby
      have hb : b = a ⊔ (b ⊓ y) := le_antisymm
        (by
          have hta : t ≤ a := le_sup_right.trans hxa
          calc b ≤ (a ⊔ y) ⊓ b :=
                le_inf (hby.trans (sup_comm y t ▸ sup_le_sup_right hta y)) le_rfl
            _ = a ⊔ y ⊓ b := sup_inf_assoc_of_le y hab.le
            _ = a ⊔ b ⊓ y := by rw [inf_comm])
        (sup_le hab.le inf_le_left)
      have hcov' : a ⊓ y ⋖ b ⊓ y := by
        have hc : a ⊓ (b ⊓ y) ⋖ b ⊓ y := inf_covBy_of_covBy_sup_left (hb ▸ hab)
        rwa [← inf_assoc, inf_eq_left.mpr hab.le] at hc
      exact hr (a ⊓ y) (b ⊓ y)
        (by rw [inf_eq_left.mpr hxy]; exact le_inf (le_sup_left.trans hxa) hxy) hcov'
        (by rw [sup_eq_right.mpr hxy]; exact inf_le_right)
        (θ.inf hθ (θ.refl y))
  let ψ : LatticeCon L := ofStep R hrefl h₂ h₃ h₄
  refine ⟨ψ, disjoint_iff.mpr (LatticeCon.ext fun x y ↦
      ⟨fun ⟨hθ, hψ⟩ ↦ ?_, fun h ↦ h ▸ ⟨θ.refl x, hrefl x⟩⟩),
    codisjoint_iff.mpr (LatticeCon.ext fun x y ↦ iff_of_true ?_ trivial)⟩
  · by_contra hne
    have hlt : x ⊓ y < x ⊔ y := lt_of_le_of_ne inf_le_sup
      (fun heq ↦ hne (le_antisymm (le_sup_left.trans (heq.symm.le.trans inf_le_right))
        (le_sup_right.trans (heq.symm.le.trans inf_le_left))))
    obtain ⟨m, hm_lt, hm_min⟩ := ‹WellFoundedLT L›.exists_minimal
      {z : L | x ⊓ y < z ∧ z ≤ x ⊔ y} ⟨x ⊔ y, hlt, le_rfl⟩
    have hcov : x ⊓ y ⋖ m := ⟨hm_lt.1, fun c hc₁ hc₂ ↦
      hc₂.not_gt (lt_of_le_of_ne (hm_min ⟨hc₁, hc₂.le.trans hm_lt.2⟩ hc₂.le) hc₂.ne')⟩
    have hθm : θ (x ⊓ y) m := by
      have h1 := θ.inf (θ.r_inf_sup_iff.mpr hθ) (θ.refl m)
      rwa [inf_eq_left.mpr hm_lt.1.le, inf_eq_right.mpr hm_lt.2] at h1
    exact ((ofStep_apply R hrefl h₂ h₃ h₄ x y).mp hψ) (x ⊓ y) m le_rfl hcov hm_lt.2 hθm
  · suffices hchain : ∀ a b : L, a ≤ b → (θ ⊔ ψ) a b by
      exact (θ ⊔ ψ).r_inf_sup_iff.mp (hchain (x ⊓ y) (x ⊔ y) inf_le_sup)
    intro a b
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      intro hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact (θ ⊔ ψ).refl a
      · obtain ⟨m, hm_lt, hm_min⟩ := ‹WellFoundedLT L›.exists_minimal
          {z : L | a < z ∧ z ≤ b} ⟨b, hlt, le_rfl⟩
        have hcov : a ⋖ m := ⟨hm_lt.1, fun c hc₁ hc₂ ↦
          hc₂.not_gt (lt_of_le_of_ne (hm_min ⟨hc₁, hc₂.le.trans hm_lt.2⟩ hc₂.le) hc₂.ne')⟩
        have hstep : (θ ⊔ ψ) a m := by
          by_cases hθam : θ a m
          · exact le_sup_left (a := θ) (b := ψ) hθam
          · refine le_sup_right (a := θ) (b := ψ) (fun u v huv hcov_uv hvm ↦ ?_)
            rw [inf_eq_left.mpr hcov.le] at huv
            rw [sup_eq_right.mpr hcov.le] at hvm
            have hu : u = a := by
              by_contra hne_ua
              exact hcov.2 (lt_of_le_of_ne huv (Ne.symm hne_ua)) (hcov_uv.lt.trans_le hvm)
            subst hu
            have hv : v = m := by
              by_contra hne_vm
              exact hcov.2 hcov_uv.lt (lt_of_le_of_ne hvm hne_vm)
            subst hv
            exact hθam
        exact (θ ⊔ ψ).trans hstep (ih m hm_lt.1 hm_lt.2)

/-- Grätzer–Schmidt theorem: every modular lattice `L` satisfying `WellFoundedLT` and
`WellFoundedGT` has a complete Boolean algebra of congruences `LatticeCon L`. -/
@[instance_reducible]
noncomputable def booleanAlgebraOfWellFoundedModular (L : Type*) [Lattice L] [WellFoundedLT L]
    [WellFoundedGT L] [IsModularLattice L] : CompleteBooleanAlgebra (LatticeCon L) where
  sdiff x y := x ⊓ yᶜ
  inf_compl_le_bot x := (inf_compl_eq_bot (a := x)).le
  top_le_sup_compl x := by
    exact top_le_sup_compl_of_complementedFrame
      (complementedLattice_of_wellFounded_isModularLattice L) x
  le_sup_inf _ _ _ := le_sup_inf
  himp_eq x y := by
    exact himp_eq_of_complementedFrame (complementedLattice_of_wellFounded_isModularLattice L) x y
  sdiff_eq _ _ := rfl

/-- Underlying `sdiff` operation of `LatticeCon.booleanAlgebraOfWellFoundedModular`. -/
lemma booleanAlgebraOfWellFoundedModular_def (L : Type*) [Lattice L] [WellFoundedLT L]
    [WellFoundedGT L] [IsModularLattice L] :
    (booleanAlgebraOfWellFoundedModular L).sdiff = fun x y ↦ x ⊓ yᶜ := rfl

/-- Relative complement operation of `LatticeCon.booleanAlgebraOfWellFoundedModular`. -/
@[simp, grind =]
lemma booleanAlgebraOfWellFoundedModular_sdiff (L : Type*) [Lattice L] [WellFoundedLT L]
    [WellFoundedGT L] [IsModularLattice L] (x y : LatticeCon L) :
    (booleanAlgebraOfWellFoundedModular L).sdiff x y = x ⊓ yᶜ := rfl

/-- Every finite modular lattice `L` has a complete Boolean algebra of congruences
`LatticeCon L`. -/
@[instance_reducible]
noncomputable def booleanAlgebraOfFiniteModular (L : Type*) [Lattice L] [Finite L]
    [IsModularLattice L] : CompleteBooleanAlgebra (LatticeCon L) :=
  booleanAlgebraOfWellFoundedModular L

/-- Underlying `sdiff` operation of `LatticeCon.booleanAlgebraOfFiniteModular`. -/
lemma booleanAlgebraOfFiniteModular_def (L : Type*) [Lattice L] [Finite L]
    [IsModularLattice L] :
    (booleanAlgebraOfFiniteModular L).sdiff = fun x y ↦ x ⊓ yᶜ := rfl

/-- Relative complement operation of `LatticeCon.booleanAlgebraOfFiniteModular`. -/
@[simp, grind =]
lemma booleanAlgebraOfFiniteModular_sdiff (L : Type*) [Lattice L] [Finite L]
    [IsModularLattice L] (x y : LatticeCon L) :
    (booleanAlgebraOfFiniteModular L).sdiff x y = x ⊓ yᶜ :=
  congrFun₂ (booleanAlgebraOfFiniteModular_def L) x y

end LatticeCon

end CongruenceBooleanAlgebras

section InfPrimeSumEquiv

/-- Transfer of `InfPrime` across an `OrderIso`. -/
lemma OrderIso.infPrime_iff {A B : Type*} [SemilatticeInf A] [SemilatticeInf B]
    (e : A ≃o B) {x : A} : InfPrime (e x) ↔ InfPrime x := by
  refine ⟨fun ⟨hmax, hpr⟩ ↦ ⟨fun hm ↦ hmax fun b hbx ↦ ?_, fun a₁ a₂ ha ↦ ?_⟩,
    fun ⟨hmax, hpr⟩ ↦ ⟨fun hm ↦ hmax fun a hax ↦ ?_, fun b₁ b₂ hb ↦ ?_⟩⟩
  · have h1 : x ≤ e.symm b := e.le_symm_apply.mpr hbx
    exact e.symm_apply_le.mp (hm h1)
  · have h1 : e a₁ ⊓ e a₂ ≤ e x := e.map_inf a₁ a₂ ▸ e.monotone ha
    exact (hpr h1).imp e.map_rel_iff.mp e.map_rel_iff.mp
  · exact e.map_rel_iff.mp (hm (e.map_rel_iff.mpr hax))
  · have h1 : e.symm b₁ ⊓ e.symm b₂ ≤ x := by
      rw [← e.symm.map_inf]
      exact (e.symm_apply_le).mpr hb
    exact (hpr h1).imp (fun h ↦ (e.symm_apply_le).mp h) (fun h ↦ (e.symm_apply_le).mp h)

/-- In a product `A × B` of meet-semilattices with `⊤`, `p` satisfies `InfPrime` if and only if
either `p.1` satisfies `InfPrime` and `p.2 = ⊤`, or `p.1 = ⊤` and `p.2` satisfies `InfPrime`. -/
theorem Prod.infPrime_iff {A B : Type*} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] {p : A × B} :
    InfPrime p ↔ (InfPrime p.1 ∧ p.2 = ⊤) ∨ (p.1 = ⊤ ∧ InfPrime p.2) := by
  rw [InfPrime, isMax_iff_eq_top, InfPrime, isMax_iff_eq_top, InfPrime, isMax_iff_eq_top]
  constructor
  · rintro ⟨hne, hpr⟩
    have hsplit : (p.1, (⊤ : B)) ⊓ ((⊤ : A), p.2) ≤ p := by simp
    rcases hpr hsplit with h₁ | h₂
    · have hp2 : p.2 = ⊤ := top_le_iff.mp h₁.2
      refine Or.inl ⟨⟨fun hp1 ↦ hne (Prod.ext hp1 hp2), fun a₁ a₂ ha ↦ ?_⟩, hp2⟩
      have hm : (a₁, (⊤ : B)) ⊓ (a₂, (⊤ : B)) ≤ p := ⟨ha, (top_inf_eq ⊤).trans_le hp2.symm.le⟩
      exact (hpr hm).imp And.left And.left
    · have hp1 : p.1 = ⊤ := top_le_iff.mp h₂.1
      refine Or.inr ⟨hp1, ⟨fun hp2 ↦ hne (Prod.ext hp1 hp2), fun b₁ b₂ hb ↦ ?_⟩⟩
      have hm : ((⊤ : A), b₁) ⊓ ((⊤ : A), b₂) ≤ p := ⟨(top_inf_eq ⊤).trans_le hp1.symm.le, hb⟩
      exact (hpr hm).imp And.right And.right
  · rintro (⟨⟨hne1, hpr1⟩, hp2⟩ | ⟨hp1, ⟨hne2, hpr2⟩⟩)
    · refine ⟨fun htop ↦ hne1 (congrArg Prod.fst htop), fun q₁ q₂ hle ↦ ?_⟩
      exact (hpr1 hle.1).imp (fun h ↦ ⟨h, hp2 ▸ le_top⟩) (fun h ↦ ⟨h, hp2 ▸ le_top⟩)
    · refine ⟨fun htop ↦ hne2 (congrArg Prod.snd htop), fun q₁ q₂ hle ↦ ?_⟩
      exact (hpr2 hle.2).imp (fun h ↦ ⟨hp1 ▸ le_top, h⟩) (fun h ↦ ⟨hp1 ▸ le_top, h⟩)

/-- Any order isomorphism `A × B ≃o C` between meet-semilattices with `⊤` induces a canonical
bijection between `{a : A // InfPrime a} ⊕ {b : B // InfPrime b}` and `{c : C // InfPrime c}`. -/
noncomputable def OrderIso.infPrimeSumEquiv {A B C : Type*}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B] [SemilatticeInf C]
    (e : A × B ≃o C) :
    {a : A // InfPrime a} ⊕ {b : B // InfPrime b} ≃ {c : C // InfPrime c} where
  toFun
    | Sum.inl a => ⟨e (a.val, ⊤), e.infPrime_iff.mpr (Prod.infPrime_iff.mpr
        (Or.inl ⟨a.property, rfl⟩))⟩
    | Sum.inr b => ⟨e (⊤, b.val), e.infPrime_iff.mpr (Prod.infPrime_iff.mpr
        (Or.inr ⟨rfl, b.property⟩))⟩
  invFun c :=
    @dite _ ((e.symm c.val).2 = ⊤ ∧ (e.symm c.val).1 ≠ ⊤) (Classical.propDecidable _)
      (fun h ↦ Sum.inl ⟨(e.symm c.val).1,
        ((Prod.infPrime_iff.mp (e.symm.infPrime_iff.mpr c.property)).resolve_right
          fun h₂ ↦ h.2 h₂.1).1⟩)
      (fun h ↦ Sum.inr ⟨(e.symm c.val).2,
        ((Prod.infPrime_iff.mp (e.symm.infPrime_iff.mpr c.property)).resolve_left
          fun h₁ ↦ h ⟨h₁.2, h₁.1.ne_top⟩).2⟩)
  left_inv x := by
    rcases x with a | b
    · have h : (e.symm (e (a.val, ⊤))).2 = ⊤ ∧ (e.symm (e (a.val, ⊤))).1 ≠ ⊤ := by
        rw [e.symm_apply_apply]; exact ⟨rfl, a.property.ne_top⟩
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true h)]
      exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst (e.symm_apply_apply (a.val, ⊤))))
    · have h : ¬ ((e.symm (e (⊤, b.val))).2 = ⊤ ∧ (e.symm (e (⊤, b.val))).1 ≠ ⊤) := by
        rw [e.symm_apply_apply]; exact fun hc ↦ b.property.ne_top hc.1
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false h)]
      exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd (e.symm_apply_apply (⊤, b.val))))
  right_inv c := by
    rcases Prod.infPrime_iff.mp (e.symm.infPrime_iff.mpr c.property) with ⟨hp1, hp2⟩ | ⟨hp1, _⟩
    · have h : (e.symm c.val).2 = ⊤ ∧ (e.symm c.val).1 ≠ ⊤ := ⟨hp2, hp1.ne_top⟩
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true h)]
      have hpair : ((e.symm c.val).1, (⊤ : B)) = e.symm c.val := Prod.ext rfl hp2.symm
      exact Subtype.ext ((congrArg e hpair).trans (e.apply_symm_apply c.val))
    · have h : ¬ ((e.symm c.val).2 = ⊤ ∧ (e.symm c.val).1 ≠ ⊤) := fun hc ↦ hc.2 hp1
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false h)]
      have hpair : ((⊤ : A), (e.symm c.val).2) = e.symm c.val := Prod.ext hp1.symm rfl
      exact Subtype.ext ((congrArg e hpair).trans (e.apply_symm_apply c.val))

/-- Underlying function of `OrderIso.infPrimeSumEquiv` expressed via `Sum.elim`. -/
lemma OrderIso.infPrimeSumEquiv_def {A B C : Type*}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B] [SemilatticeInf C]
    (e : A × B ≃o C) :
    (e.infPrimeSumEquiv : {a : A // InfPrime a} ⊕ {b : B // InfPrime b} → {c : C // InfPrime c}) =
      Sum.elim
        (fun a ↦ ⟨e (a.val, ⊤), e.infPrime_iff.mpr (Prod.infPrime_iff.mpr
            (Or.inl ⟨a.property, rfl⟩))⟩)
        (fun b ↦ ⟨e (⊤, b.val), e.infPrime_iff.mpr (Prod.infPrime_iff.mpr
            (Or.inr ⟨rfl, b.property⟩))⟩) := by
  ext x; cases x <;> rfl

/-- Evaluation of `OrderIso.infPrimeSumEquiv` on `Sum.inl`. -/
@[simp, grind =]
lemma OrderIso.infPrimeSumEquiv_apply_inl {A B C : Type*}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B] [SemilatticeInf C]
    (e : A × B ≃o C) (a : {a : A // InfPrime a}) :
    (e.infPrimeSumEquiv (Sum.inl a)).val = e (a.val, ⊤) := rfl

/-- Evaluation of `OrderIso.infPrimeSumEquiv` on `Sum.inr`. -/
@[simp, grind =]
lemma OrderIso.infPrimeSumEquiv_apply_inr {A B C : Type*}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B] [SemilatticeInf C]
    (e : A × B ≃o C) (b : {b : B // InfPrime b}) :
    (e.infPrimeSumEquiv (Sum.inr b)).val = e (⊤, b.val) := rfl

/-- Inverse evaluation of `OrderIso.infPrimeSumEquiv` on left-factor prime elements. -/
@[simp, grind =]
lemma OrderIso.infPrimeSumEquiv_symm_apply_inl {A B C : Type*}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B] [SemilatticeInf C]
    (e : A × B ≃o C) (a : {a : A // InfPrime a}) :
    e.infPrimeSumEquiv.symm ⟨e (a.val, ⊤),
      e.infPrime_iff.mpr (Prod.infPrime_iff.mpr (Or.inl ⟨a.property, rfl⟩))⟩ = Sum.inl a :=
  e.infPrimeSumEquiv.symm_apply_apply (Sum.inl a)

/-- Inverse evaluation of `OrderIso.infPrimeSumEquiv` on right-factor prime elements. -/
@[simp, grind =]
lemma OrderIso.infPrimeSumEquiv_symm_apply_inr {A B C : Type*}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B] [SemilatticeInf C]
    (e : A × B ≃o C) (b : {b : B // InfPrime b}) :
    e.infPrimeSumEquiv.symm ⟨e (⊤, b.val),
      e.infPrime_iff.mpr (Prod.infPrime_iff.mpr (Or.inr ⟨rfl, b.property⟩))⟩ = Sum.inr b :=
  e.infPrimeSumEquiv.symm_apply_apply (Sum.inr b)

end InfPrimeSumEquiv
