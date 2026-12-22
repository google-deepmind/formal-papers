module

public import PaperLib.GroupTheory.FixedSubgroup.Quotient
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Lang–Steinberg Orbit Correspondence and Quotient Descent of Twisted Conjugacy Classes

For a group endomorphism `F : G →* G` whose Lang map `MonoidHom.commutatorMap F` is surjective, the
right-Lang map `g ↦ g⁻¹ * F g` is likewise surjective. This yields the pure group-theoretic core of
the Lang–Steinberg theorem for transitive `G`-actions equipped with an `F`-compatible self-map
`F_M : M → M` (`∀ g m, F_M (g • m) = F g • F_M m`):

1. **Right-Lang map and untwisted conjugacy**: equivalence between surjectivity of `g ↦ g⁻¹ * F g`
   and surjectivity of `MonoidHom.commutatorMap F`, the right-multiplication twisted-conjugacy
   cocycle rule `(g * h)⁻¹ * F (g * h) = twistedConj F h⁻¹ (g⁻¹ * F g)`, identification of
   `MonoidHom.TwistedConjClasses (MonoidHom.id G)` with ordinary conjugacy classes `ConjClasses G`,
   and an explicit witness on `Equiv.Perm (Fin 3)` separating `{ u⁻¹ * w * F u }` from the reversed
   convention `{ F u * w * u⁻¹ }`.
2. **Quotient descent of twisted conjugacy classes**: for an `F`-invariant normal subgroup
   `N ◁ G`, the canonical pushforward from `MonoidHom.TwistedConjClasses F` to
   `MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd N F hN)`
   is bijective whenever every inner-twisted restriction
   `N.restrictEnd ((MulAut.conj w).toMonoidHom.comp F) _` has surjective Lang map.
3. **Lang–Steinberg fixed-point existence and orbit bijection**: construction of the
   `fixedSubgroup F`-invariant subaction `MulAction.fixedPointsSubMulAction F F_M hF_M`, existence
   of an `F_M`-fixed point on any nonempty pretransitive `G`-set under surjective `commutatorMap F`,
   canonical bijection `MulAction.orbitQuotientEquivTwistedConjClasses` between `G^F`-orbits on
   `M^F` and `MonoidHom.TwistedConjClasses ((stabilizer G m₀).restrictEnd F _)`, and its quotient
   descent `MulAction.orbitQuotientEquivDescendEndTwistedConjClasses` along a normal subgroup
   `H₀ ◁ stabilizer G m₀`.

## Main declarations

- `MonoidHom.commutatorMap_inv`, `MonoidHom.surjective_inv_mul_iff_surjective_commutatorMap`,
  `MonoidHom.inv_mul_mul_right`, `MonoidHom.inv_mul_mul_left_of_mem_fixedSubgroup`
- `MonoidHom.twistedConj_id`, `MonoidHom.isTwistedConj_id_iff_isConj`,
  `MonoidHom.TwistedConjClasses.equivConjClasses`
- `QuotientGroup.mem_normal_conj_comp`, `QuotientGroup.descendEnd_conj_comp`,
  `QuotientGroup.bijective_twistedConjClasses_map_mk'`,
  `QuotientGroup.twistedConjClassesEquivDescendEnd`
- `MulAction.fixedPointsSubMulAction`, `MulAction.exists_fixed_of_surjective_commutatorMap`,
  `MulAction.nonempty_fixedPointsSubMulAction_of_surjective_commutatorMap`,
  `MulAction.mem_stabilizer_map_of_fixed`, `MulAction.smul_mem_fixedPointsSubMulAction_iff`,
  `MulAction.orbitQuotientEquivTwistedConjClasses`,
  `MulAction.orbitQuotientEquivDescendEndTwistedConjClasses`
- `MonoidHom.reversed_twistedConj_ne_twistedConj_perm_fin_three_witness`,
  `MulAction.orbitQuotientEquivTwistedConjClasses_zmod_nine_witness`,
  `MulAction.not_exists_fixed_without_surjective_commutatorMap_witness`

## References

* Jianbei An, Heiko Dietrich, Alastair J. Litterick, *Elementary abelian subgroups: from
  algebraic groups to finite groups*, arXiv:2303.02364 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MonoidHom

open TauCeti

section RightLangAndIdentity

variable {G : Type*} [Group G]

/-- Evaluating the Lang map `MonoidHom.commutatorMap F` at `g⁻¹` yields the right-Lang expression
`g⁻¹ * F g`. -/
@[grind =]
theorem commutatorMap_inv (F : G →* G) (g : G) :
    commutatorMap F g⁻¹ = g⁻¹ * F g := by
  rw [commutatorMap_apply, div_eq_mul_inv, map_inv, inv_inv]

/-- The right-Lang map `g ↦ g⁻¹ * F g` is surjective if and only if the Lang map
`MonoidHom.commutatorMap F` is surjective. -/
theorem surjective_inv_mul_iff_surjective_commutatorMap (F : G →* G) :
    Function.Surjective (fun g : G ↦ g⁻¹ * F g) ↔ Function.Surjective (commutatorMap F) := by
  have hcomp : (fun g : G ↦ g⁻¹ * F g) = commutatorMap F ∘ Inv.inv :=
    funext fun g ↦ (commutatorMap_inv F g).symm
  rw [hcomp]
  exact ⟨fun h x ↦ let ⟨g, hg⟩ := h x; ⟨g⁻¹, hg⟩,
    fun h x ↦ let ⟨g, hg⟩ := h x; ⟨g⁻¹, by simpa using hg⟩⟩

/-- Right-multiplication twisted-conjugacy cocycle rule for the right-Lang map:
`(g * h)⁻¹ * F (g * h) = twistedConj F h⁻¹ (g⁻¹ * F g)`. -/
theorem inv_mul_mul_right (F : G →* G) (g h : G) :
    (g * h)⁻¹ * F (g * h) = twistedConj F h⁻¹ (g⁻¹ * F g) := by
  simp only [twistedConj_def, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]

/-- Left multiplication by an element of `TauCeti.fixedSubgroup F` leaves `g⁻¹ * F g` unchanged. -/
theorem inv_mul_mul_left_of_mem_fixedSubgroup (F : G →* G) {x : G} (hx : x ∈ fixedSubgroup F)
    (g : G) :
    (x * g)⁻¹ * F (x * g) = g⁻¹ * F g := by
  rw [mul_inv_rev, map_mul, mem_fixedSubgroup.mp hx, mul_assoc, inv_mul_cancel_left]

/-- For the identity endomorphism `MonoidHom.id G`, `MonoidHom.twistedConj` reduces to ordinary
inner conjugation `g * x * g⁻¹`. -/
@[simp, grind =]
theorem twistedConj_id (g x : G) :
    twistedConj (MonoidHom.id G) g x = g * x * g⁻¹ :=
  rfl

/-- Two elements of a group `G` are `MonoidHom.id G`-twisted conjugate if and only if they are
conjugate (`IsConj`). -/
theorem isTwistedConj_id_iff_isConj {x y : G} :
    IsTwistedConj (MonoidHom.id G) x y ↔ IsConj x y := by
  simp only [isTwistedConj_iff, twistedConj_id, isConj_iff]

namespace TwistedConjClasses

variable (G) in
/-- Canonical bijection between `MonoidHom.TwistedConjClasses (MonoidHom.id G)` and ordinary
conjugacy classes `ConjClasses G`. -/
def equivConjClasses :
    TwistedConjClasses (MonoidHom.id G) ≃ ConjClasses G where
  toFun := Quotient.lift (s := twistedConjSetoid (MonoidHom.id G)) ConjClasses.mk fun _ _ h ↦
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isTwistedConj_id_iff_isConj.mp h)
  invFun := Quotient.lift (s := IsConj.setoid G) (TwistedConjClasses.mk (MonoidHom.id G))
    fun _ _ h ↦ mk_eq_mk_iff.mpr (isTwistedConj_id_iff_isConj.mpr h)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

variable (G) in
/-- Structural unfolding equation for `MonoidHom.TwistedConjClasses.equivConjClasses`. -/
theorem equivConjClasses_def :
    equivConjClasses G =
      { toFun := Quotient.lift (s := twistedConjSetoid (MonoidHom.id G)) ConjClasses.mk
          fun _ _ h ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (isTwistedConj_id_iff_isConj.mp h)
        invFun := Quotient.lift (s := IsConj.setoid G) (TwistedConjClasses.mk (MonoidHom.id G))
          fun _ _ h ↦ mk_eq_mk_iff.mpr (isTwistedConj_id_iff_isConj.mpr h)
        left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl } :=
  rfl

/-- `MonoidHom.TwistedConjClasses.equivConjClasses G` sends `[x]_{id}` to `ConjClasses.mk x`. -/
@[simp, grind =]
theorem equivConjClasses_mk (x : G) :
    equivConjClasses G (TwistedConjClasses.mk (MonoidHom.id G) x) = ConjClasses.mk x :=
  rfl

/-- `(MonoidHom.TwistedConjClasses.equivConjClasses G).symm` sends `ConjClasses.mk x` to
`[x]_{id}`. -/
@[simp, grind =]
theorem equivConjClasses_symm_mk (x : G) :
    (equivConjClasses G).symm (ConjClasses.mk x) = TwistedConjClasses.mk (MonoidHom.id G) x :=
  rfl

end TwistedConjClasses

/-- Counterexample on the nontrivial group `Equiv.Perm (Fin 3)` showing that the reversed
twisted-conjugacy convention `{ F u * w * u⁻¹ | u }` differs strictly from the Lang–Steinberg
twisted conjugacy class `{ u⁻¹ * w * F u | u }` (`MonoidHom.IsTwistedConj`): for the `3`-cycle
`c = Equiv.swap 0 1 * Equiv.swap 1 2` and `F = (MulAut.conj c).toMonoidHom`, `1` lies in the
`F`-twisted conjugacy class of `c`, whereas `F u * c * u⁻¹ = c ≠ 1` for every `u`. -/
theorem reversed_twistedConj_ne_twistedConj_perm_fin_three_witness :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let F : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) := (MulAut.conj c).toMonoidHom
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsTwistedConj F c 1 ∧
      (∀ u : Equiv.Perm (Fin 3), F u * c * u⁻¹ ≠ 1) ∧
      { x : Equiv.Perm (Fin 3) | ∃ u : Equiv.Perm (Fin 3), u⁻¹ * c * F u = x } ≠
        { x : Equiv.Perm (Fin 3) | ∃ u : Equiv.Perm (Fin 3), F u * c * u⁻¹ = x } := by
  intro c F
  have hc_ne : c ≠ 1 := by decide
  have htw : IsTwistedConj F c 1 := by
    refine ⟨Equiv.swap 0 1, ?_⟩
    rw [twistedConj_def]
    decide
  have hrev : ∀ u : Equiv.Perm (Fin 3), F u * c * u⁻¹ ≠ 1 := by
    intro u
    have hval : F u * c * u⁻¹ = c := by
      simp [F, MulAut.conj_apply, mul_assoc]
    rw [hval]
    exact hc_ne
  refine ⟨⟨1, c, hc_ne.symm⟩, htw, hrev, ?_⟩
  intro heq
  have hmem : (1 : Equiv.Perm (Fin 3)) ∈
      { x : Equiv.Perm (Fin 3) | ∃ u : Equiv.Perm (Fin 3), u⁻¹ * c * F u = x } := by
    obtain ⟨u, hu⟩ := htw
    refine ⟨u⁻¹, ?_⟩
    rw [inv_inv, map_inv, ← twistedConj_def]
    exact hu
  rw [heq] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact hrev u hu

end RightLangAndIdentity

end MonoidHom

namespace QuotientGroup

open TauCeti

section TwistedConjDescent

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- If `N ◁ G` is `F`-invariant, then `N` is also invariant under every inner-twisted endomorphism
`((MulAut.conj w).toMonoidHom).comp F`. -/
theorem mem_normal_conj_comp (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) (w : G) {x : G} (hx : x ∈ N) :
    (((MulAut.conj w).toMonoidHom).comp F) x ∈ N := by
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
    ‹N.Normal›.conj_mem (F x) (hN x hx) w

/-- Descending the inner-twisted endomorphism `((MulAut.conj w).toMonoidHom).comp F` along an
`F`-invariant normal subgroup `N ◁ G` equals inner-twisting `QuotientGroup.descendEnd N F hN` by
the coset `QuotientGroup.mk w`. -/
theorem descendEnd_conj_comp (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) (w : G) :
    QuotientGroup.descendEnd N (((MulAut.conj w).toMonoidHom).comp F)
        (fun _ hx ↦ mem_normal_conj_comp N F hN w hx) =
      ((MulAut.conj (QuotientGroup.mk w : G ⧸ N)).toMonoidHom).comp
        (QuotientGroup.descendEnd N F hN) := by
  refine MonoidHom.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H x =>
    simp [MulAut.conj_apply]

/-- For an `F`-invariant normal subgroup `N ◁ G`, if every inner-twisted restriction
`N.restrictEnd (((MulAut.conj w).toMonoidHom).comp F) _` has surjective Lang map, then the
canonical pushforward `TwistedConjClasses F → TwistedConjClasses (descendEnd N F hN)` along
`QuotientGroup.mk' N` is bijective. -/
theorem bijective_twistedConjClasses_map_mk' (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : ∀ w : G, Function.Surjective (MonoidHom.commutatorMap
      (N.restrictEnd (((MulAut.conj w).toMonoidHom).comp F)
        (fun _ hx ↦ mem_normal_conj_comp N F hN w hx)))) :
    Function.Bijective
      (MonoidHom.TwistedConjClasses.map (QuotientGroup.mk' N)
        (mk'_comp_eq_descendEnd_comp_mk' N F hN)) := by
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using MonoidHom.TwistedConjClasses.induction_on with
    | h x =>
      induction q₂ using MonoidHom.TwistedConjClasses.induction_on with
      | h y =>
        rw [MonoidHom.TwistedConjClasses.map_mk, MonoidHom.TwistedConjClasses.map_mk,
          MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff] at hq
        obtain ⟨qu, hqu⟩ := hq
        induction qu using QuotientGroup.induction_on with
        | H u =>
          set x' : G := MonoidHom.twistedConj F u x
          have hmk : (QuotientGroup.mk x' : G ⧸ N) = QuotientGroup.mk y := by
            simpa [x', MonoidHom.twistedConj_def, QuotientGroup.mk'_apply] using hqu
          have hn : y * x'⁻¹ ∈ N := by
            rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
            exact hmk.symm
          obtain ⟨k, hk⟩ := hlang x' ⟨y * x'⁻¹, hn⟩
          have hk' : (k : G) * (x' * F (k : G) * x'⁻¹)⁻¹ = y * x'⁻¹ := by
            have hval := congrArg Subtype.val hk
            simpa [MonoidHom.commutatorMap_apply, div_eq_mul_inv,
              Subgroup.coe_restrictEnd_apply, MulAut.conj_apply] using hval
          have htw_k : MonoidHom.twistedConj F (k : G) x' = y := by
            rw [MonoidHom.twistedConj_def]
            have h1 := congrArg (fun z ↦ z * x') hk'
            simpa [mul_inv_rev, mul_assoc] using h1
          rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff]
          exact ⟨(k : G) * u, by rw [MonoidHom.twistedConj_mul]; exact htw_k⟩
  · intro q
    induction q using MonoidHom.TwistedConjClasses.induction_on with
    | h a =>
      induction a using QuotientGroup.induction_on with
      | H x =>
        exact ⟨MonoidHom.TwistedConjClasses.mk F x, rfl⟩

/-- Canonical bijection
`MonoidHom.TwistedConjClasses F ≃ MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd N F hN)`
induced by `QuotientGroup.mk' N` when every inner-twisted restriction of `F` to `N` has surjective
Lang map. -/
noncomputable def twistedConjClassesEquivDescendEnd (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : ∀ w : G, Function.Surjective (MonoidHom.commutatorMap
      (N.restrictEnd (((MulAut.conj w).toMonoidHom).comp F)
        (fun _ hx ↦ mem_normal_conj_comp N F hN w hx)))) :
    MonoidHom.TwistedConjClasses F ≃
      MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd N F hN) :=
  Equiv.ofBijective
    (MonoidHom.TwistedConjClasses.map (QuotientGroup.mk' N)
      (mk'_comp_eq_descendEnd_comp_mk' N F hN))
    (bijective_twistedConjClasses_map_mk' N F hN hlang)

/-- Structural unfolding equation for `QuotientGroup.twistedConjClassesEquivDescendEnd`. -/
theorem twistedConjClassesEquivDescendEnd_def (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : ∀ w : G, Function.Surjective (MonoidHom.commutatorMap
      (N.restrictEnd (((MulAut.conj w).toMonoidHom).comp F)
        (fun _ hx ↦ mem_normal_conj_comp N F hN w hx)))) :
    twistedConjClassesEquivDescendEnd N F hN hlang =
      Equiv.ofBijective
        (MonoidHom.TwistedConjClasses.map (QuotientGroup.mk' N)
          (mk'_comp_eq_descendEnd_comp_mk' N F hN))
        (bijective_twistedConjClasses_map_mk' N F hN hlang) :=
  rfl

/-- `QuotientGroup.twistedConjClassesEquivDescendEnd` sends `[x]_F` to `[QuotientGroup.mk x]_{F̄}`.
-/
@[simp, grind =]
theorem twistedConjClassesEquivDescendEnd_mk (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : ∀ w : G, Function.Surjective (MonoidHom.commutatorMap
      (N.restrictEnd (((MulAut.conj w).toMonoidHom).comp F)
        (fun _ hx ↦ mem_normal_conj_comp N F hN w hx)))) (x : G) :
    twistedConjClassesEquivDescendEnd N F hN hlang (MonoidHom.TwistedConjClasses.mk F x) =
      MonoidHom.TwistedConjClasses.mk (QuotientGroup.descendEnd N F hN) (QuotientGroup.mk x) :=
  rfl

/-- `QuotientGroup.twistedConjClassesEquivDescendEnd` preserves the distinguished basepoint `1`. -/
@[simp, grind =]
theorem twistedConjClassesEquivDescendEnd_one (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (hlang : ∀ w : G, Function.Surjective (MonoidHom.commutatorMap
      (N.restrictEnd (((MulAut.conj w).toMonoidHom).comp F)
        (fun _ hx ↦ mem_normal_conj_comp N F hN w hx)))) :
    twistedConjClassesEquivDescendEnd N F hN hlang 1 = 1 :=
  MonoidHom.TwistedConjClasses.map_one (QuotientGroup.mk' N)
    (mk'_comp_eq_descendEnd_comp_mk' N F hN)

end TwistedConjDescent

end QuotientGroup

namespace MulAction

open TauCeti

section FixedPointsAndOrbit

variable {G M : Type*} [Group G] [MulAction G M]

/-- The `fixedSubgroup F`-invariant subaction of `F_M`-fixed points in a `G`-set `M` equipped with
an `F`-compatible self-map `F_M : M → M` (`∀ g m, F_M (g • m) = F g • F_M m`). -/
def fixedPointsSubMulAction (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) :
    SubMulAction ↥(fixedSubgroup F) M where
  carrier := Function.fixedPoints F_M
  smul_mem' g m hm := by
    change F_M ((g : G) • m) = (g : G) • m
    rw [hF_M (g : G) m, mem_fixedSubgroup.mp g.property, hm]

/-- Structural unfolding equation for `MulAction.fixedPointsSubMulAction`. -/
theorem fixedPointsSubMulAction_def (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) :
    fixedPointsSubMulAction F F_M hF_M =
      { carrier := Function.fixedPoints F_M
        smul_mem' := fun g m hm ↦ by
          change F_M ((g : G) • m) = (g : G) • m
          rw [hF_M (g : G) m, mem_fixedSubgroup.mp g.property, hm] } :=
  rfl

/-- Membership in `MulAction.fixedPointsSubMulAction F F_M hF_M` is equivalent to `F_M m = m`. -/
@[simp, grind =]
theorem mem_fixedPointsSubMulAction (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) {m : M} :
    m ∈ fixedPointsSubMulAction F F_M hF_M ↔ F_M m = m :=
  Iff.rfl

/-- The underlying set of `MulAction.fixedPointsSubMulAction F F_M hF_M` is
`Function.fixedPoints F_M`. -/
theorem coe_fixedPointsSubMulAction (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) :
    (fixedPointsSubMulAction F F_M hF_M : Set M) = Function.fixedPoints F_M :=
  rfl

/-- **Lang–Steinberg fixed-point existence**: if `G` acts pretransitively on a nonempty type `M`,
`F_M : M → M` is `F`-compatible (`∀ g m, F_M (g • m) = F g • F_M m`), and the Lang map
`MonoidHom.commutatorMap F` is surjective, then `F_M` admits a fixed point in `M`. -/
theorem exists_fixed_of_surjective_commutatorMap [IsPretransitive G M] [Nonempty M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F)) :
    ∃ m : M, F_M m = m := by
  obtain ⟨m₁⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := exists_smul_eq G m₁ (F_M m₁)
  obtain ⟨g, hg⟩ := hlang x⁻¹
  have hgx : F g * g⁻¹ = x := by
    have hinv := congrArg Inv.inv hg
    simpa [MonoidHom.commutatorMap_apply, div_eq_mul_inv] using hinv
  refine ⟨g⁻¹ • m₁, ?_⟩
  calc F_M (g⁻¹ • m₁) = F g⁻¹ • F_M m₁ := hF_M g⁻¹ m₁
    _ = (F g)⁻¹ • (x • m₁) := by rw [map_inv, hx]
    _ = ((F g)⁻¹ * x) • m₁ := (mul_smul _ _ _).symm
    _ = g⁻¹ • m₁ := by rw [← hgx, inv_mul_cancel_left]

/-- Under the hypotheses of `MulAction.exists_fixed_of_surjective_commutatorMap`, the fixed-point
subaction `MulAction.fixedPointsSubMulAction F F_M hF_M` is nonempty. -/
theorem nonempty_fixedPointsSubMulAction_of_surjective_commutatorMap [IsPretransitive G M]
    [Nonempty M] (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F)) :
    Nonempty ↥(fixedPointsSubMulAction F F_M hF_M) :=
  let ⟨m, hm⟩ := exists_fixed_of_surjective_commutatorMap F F_M hF_M hlang
  ⟨⟨m, hm⟩⟩

/-- The stabilizer `MulAction.stabilizer G m₀` of an `F_M`-fixed point `m₀` is `F`-invariant. -/
theorem mem_stabilizer_map_of_fixed (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) {m₀ : M} (hm₀ : F_M m₀ = m₀)
    {h : G} (hh : h ∈ stabilizer G m₀) :
    F h ∈ stabilizer G m₀ := by
  rw [mem_stabilizer_iff] at hh ⊢
  calc F h • m₀ = F h • F_M m₀ := by rw [hm₀]
    _ = F_M (h • m₀) := (hF_M h m₀).symm
    _ = F_M m₀ := by rw [hh]
    _ = m₀ := hm₀

/-- For an `F_M`-fixed basepoint `m₀`, the translate `g • m₀` lies in
`MulAction.fixedPointsSubMulAction F F_M hF_M` if and only if `g⁻¹ * F g ∈ stabilizer G m₀`. -/
theorem smul_mem_fixedPointsSubMulAction_iff (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) {m₀ : M} (hm₀ : F_M m₀ = m₀) (g : G) :
    g • m₀ ∈ fixedPointsSubMulAction F F_M hF_M ↔ g⁻¹ * F g ∈ stabilizer G m₀ := by
  rw [mem_fixedPointsSubMulAction, mem_stabilizer_iff, hF_M g m₀, hm₀, mul_smul,
    inv_smul_eq_iff]

private theorem isTwistedConj_of_same_fixedSubgroup_orbit (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) {m₀ : M} (hm₀ : F_M m₀ = m₀)
    {g₁ g₂ : G} (hg₁ : g₁⁻¹ * F g₁ ∈ stabilizer G m₀) (hg₂ : g₂⁻¹ * F g₂ ∈ stabilizer G m₀)
    {x : ↥(fixedSubgroup F)} (hx : (x : G) • (g₁ • m₀) = g₂ • m₀) :
    MonoidHom.IsTwistedConj
      ((stabilizer G m₀).restrictEnd F (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh))
      ⟨g₁⁻¹ * F g₁, hg₁⟩ ⟨g₂⁻¹ * F g₂, hg₂⟩ := by
  have hh_mem : g₁⁻¹ * (x : G)⁻¹ * g₂ ∈ stabilizer G m₀ := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, ← hx, inv_smul_smul, inv_smul_smul]
  let h : ↥(stabilizer G m₀) := ⟨g₁⁻¹ * (x : G)⁻¹ * g₂, hh_mem⟩
  have hg₂_eq : g₂ = (x : G) * g₁ * (h : G) := by
    simp only [h, mul_assoc, mul_inv_cancel_left]
  refine ⟨h⁻¹, Subtype.ext ?_⟩
  rw [MonoidHom.twistedConj_def]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_restrictEnd_apply]
  rw [hg₂_eq, MonoidHom.inv_mul_mul_right,
    MonoidHom.inv_mul_mul_left_of_mem_fixedSubgroup F x.property g₁, MonoidHom.twistedConj_def]

private theorem orbitRel_of_isTwistedConj (F : G →* G) (F_M : M → M)
    (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m) {m₀ : M} (hm₀ : F_M m₀ = m₀)
    {g₁ g₂ : G} {w₁ w₂ : ↥(stabilizer G m₀)}
    (hg₁ : g₁⁻¹ * F g₁ = (w₁ : G)) (hg₂ : g₂⁻¹ * F g₂ = (w₂ : G))
    (htw : MonoidHom.IsTwistedConj
      ((stabilizer G m₀).restrictEnd F (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh))
      w₁ w₂) :
    orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M)
      ⟨g₂ • m₀, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g₂).mpr (hg₂ ▸ w₂.property)⟩
      ⟨g₁ • m₀, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g₁).mpr
          (hg₁ ▸ w₁.property)⟩ := by
  obtain ⟨u, hu⟩ := htw
  have hu_val : (u : G) * (w₁ : G) * (F (u : G))⁻¹ = (w₂ : G) := by
    have hval := congrArg Subtype.val hu
    simpa [MonoidHom.twistedConj_def, Subgroup.coe_restrictEnd_apply] using hval
  have hFg₁ : F g₁ = g₁ * (w₁ : G) := eq_mul_of_inv_mul_eq hg₁
  have hFg₂ : F g₂ = g₂ * (w₂ : G) := eq_mul_of_inv_mul_eq hg₂
  have hx_mem : g₂ * (u : G) * g₁⁻¹ ∈ fixedSubgroup F := by
    rw [mem_fixedSubgroup, map_mul, map_mul, map_inv, hFg₂, hFg₁, ← hu_val]
    group
  refine ⟨⟨g₂ * (u : G) * g₁⁻¹, hx_mem⟩, Subtype.ext ?_⟩
  change (g₂ * (u : G) * g₁⁻¹) • (g₁ • m₀) = g₂ • m₀
  rw [mul_assoc, mul_smul, mul_smul, inv_smul_smul, mem_stabilizer_iff.mp u.property]

/-- **Lang–Steinberg Orbit Bijection**: for a pretransitive `G`-action on `M` with `F`-compatible
self-map `F_M : M → M`, surjective Lang map `MonoidHom.commutatorMap F`, and `F_M`-fixed basepoint
`m₀`, the `fixedSubgroup F`-orbits on `fixedPointsSubMulAction F F_M hF_M` are in canonical
bijection with `MonoidHom.TwistedConjClasses ((stabilizer G m₀).restrictEnd F _)`, sending the
orbit of `g • m₀` to `[g⁻¹ * F g]`. -/
noncomputable def orbitQuotientEquivTwistedConjClasses [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀) :
    orbitRel.Quotient ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M) ≃
      MonoidHom.TwistedConjClasses
        ((stabilizer G m₀).restrictEnd F
          (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) where
  toFun :=
    Quotient.lift (s := orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
      (fun m ↦
        let g : G := Classical.choose (exists_smul_eq G m₀ m.val)
        have hg : g • m₀ = m.val := Classical.choose_spec (exists_smul_eq G m₀ m.val)
        MonoidHom.TwistedConjClasses.mk _
          ⟨g⁻¹ * F g, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mp
              (hg.symm ▸ m.property)⟩)
      fun m₁ m₂ hrel ↦ by
        rcases hrel with ⟨x, hx⟩
        have hx' : (x : G) • (Classical.choose (exists_smul_eq G m₀ m₂.val) • m₀) =
            Classical.choose (exists_smul_eq G m₀ m₁.val) • m₀ := by
          rw [Classical.choose_spec (exists_smul_eq G m₀ m₂.val),
            Classical.choose_spec (exists_smul_eq G m₀ m₁.val)]
          exact congrArg Subtype.val hx
        exact (MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr
          (isTwistedConj_of_same_fixedSubgroup_orbit F F_M hF_M hm₀ _ _ hx')).symm
  invFun :=
    let hright : Function.Surjective (fun g : G ↦ g⁻¹ * F g) :=
      (MonoidHom.surjective_inv_mul_iff_surjective_commutatorMap F).mpr hlang
    Quotient.lift
      (s := MonoidHom.twistedConjSetoid
        ((stabilizer G m₀).restrictEnd F
          (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)))
      (fun w ↦
        let g : G := Classical.choose (hright (w : G))
        have hg : g⁻¹ * F g = (w : G) := Classical.choose_spec (hright (w : G))
        Quotient.mk (orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
          ⟨g • m₀, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mpr (hg ▸ w.property)⟩)
      fun w₁ w₂ htw ↦ by
        exact (Quotient.sound (orbitRel_of_isTwistedConj F F_M hF_M hm₀
          (Classical.choose_spec (hright (w₁ : G)))
          (Classical.choose_spec (hright (w₂ : G))) htw)).symm
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h m =>
      let hright := (MonoidHom.surjective_inv_mul_iff_surjective_commutatorMap F).mpr hlang
      set g₁ : G := Classical.choose (exists_smul_eq G m₀ m.val)
      have hg₁ : g₁ • m₀ = m.val := Classical.choose_spec (exists_smul_eq G m₀ m.val)
      have hw : g₁⁻¹ * F g₁ ∈ stabilizer G m₀ :=
        (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g₁).mp (hg₁.symm ▸ m.property)
      set g₂ : G := Classical.choose (hright (g₁⁻¹ * F g₁))
      have hg₂ : g₂⁻¹ * F g₂ = g₁⁻¹ * F g₁ := Classical.choose_spec (hright (g₁⁻¹ * F g₁))
      have hrel := orbitRel_of_isTwistedConj F F_M hF_M hm₀ (w₁ := ⟨g₁⁻¹ * F g₁, hw⟩)
        (w₂ := ⟨g₁⁻¹ * F g₁, hw⟩) rfl hg₂ (MonoidHom.IsTwistedConj.refl _ _)
      have hmk : (⟨g₁ • m₀, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g₁).mpr hw⟩ :
          ↥(fixedPointsSubMulAction F F_M hF_M)) = m := Subtype.ext hg₁
      rw [hmk] at hrel
      exact Quotient.sound hrel
  right_inv q := by
    induction q using MonoidHom.TwistedConjClasses.induction_on with
    | h w =>
      let hright := (MonoidHom.surjective_inv_mul_iff_surjective_commutatorMap F).mpr hlang
      set g₁ : G := Classical.choose (hright (w : G))
      have hg₁ : g₁⁻¹ * F g₁ = (w : G) := Classical.choose_spec (hright (w : G))
      have hm₁ : g₁ • m₀ ∈ fixedPointsSubMulAction F F_M hF_M :=
        (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g₁).mpr (hg₁ ▸ w.property)
      set g₂ : G := Classical.choose (exists_smul_eq G m₀ (g₁ • m₀))
      have hg₂ : g₂ • m₀ = g₁ • m₀ := Classical.choose_spec (exists_smul_eq G m₀ (g₁ • m₀))
      have htw := isTwistedConj_of_same_fixedSubgroup_orbit F F_M hF_M hm₀
        (g₁ := g₂) (g₂ := g₁)
        ((smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g₂).mp (hg₂.symm ▸ hm₁))
        (hg₁ ▸ w.property) (x := 1) (by simpa using hg₂)
      have hw_eq : (⟨g₁⁻¹ * F g₁, hg₁ ▸ w.property⟩ : ↥(stabilizer G m₀)) = w := Subtype.ext hg₁
      rw [hw_eq] at htw
      exact MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr htw

/-- Evaluating `MulAction.orbitQuotientEquivTwistedConjClasses` on the `fixedSubgroup F`-orbit of
`g • m₀` yields the twisted conjugacy class `[g⁻¹ * F g]`. -/
@[simp, grind =]
theorem orbitQuotientEquivTwistedConjClasses_mk_smul [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀) (g : G)
    (hg : g • m₀ ∈ fixedPointsSubMulAction F F_M hF_M) :
    orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀
        (Quotient.mk (orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
          ⟨g • m₀, hg⟩) =
      MonoidHom.TwistedConjClasses.mk
        ((stabilizer G m₀).restrictEnd F
          (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh))
        ⟨g⁻¹ * F g, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mp hg⟩ := by
  set g' : G := Classical.choose (exists_smul_eq G m₀ (g • m₀))
  have hg' : g' • m₀ = g • m₀ := Classical.choose_spec (exists_smul_eq G m₀ (g • m₀))
  exact MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr
    (isTwistedConj_of_same_fixedSubgroup_orbit F F_M hF_M hm₀
      (g₁ := g') (g₂ := g)
      ((smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g').mp (hg'.symm ▸ hg))
      ((smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mp hg)
      (x := 1) (by simpa using hg'))

/-- Evaluating `(MulAction.orbitQuotientEquivTwistedConjClasses ...).symm` on `[w]` produces the
`fixedSubgroup F`-orbit of `g • m₀` for any `g : G` satisfying `g⁻¹ * F g = w`. -/
theorem orbitQuotientEquivTwistedConjClasses_symm_mk [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀) (w : ↥(stabilizer G m₀)) {g : G} (hg : g⁻¹ * F g = (w : G)) :
    (orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀).symm
        (MonoidHom.TwistedConjClasses.mk
          ((stabilizer G m₀).restrictEnd F
            (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) w) =
      Quotient.mk (orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
        ⟨g • m₀, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mpr
            (hg ▸ w.property)⟩ := by
  apply (orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀).injective
  rw [Equiv.apply_symm_apply, orbitQuotientEquivTwistedConjClasses_mk_smul]
  congr 1
  exact Subtype.ext hg.symm

/-- `MulAction.orbitQuotientEquivTwistedConjClasses` sends the orbit of the basepoint `m₀` to the
distinguished class `1`. -/
@[simp, grind =]
theorem orbitQuotientEquivTwistedConjClasses_mk_self [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀) :
    orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀
        (Quotient.mk (orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
          ⟨m₀, hm₀⟩) = 1 := by
  have h1 : (⟨(1 : G) • m₀, by simpa using hm₀⟩ : ↥(fixedPointsSubMulAction F F_M hF_M)) =
      ⟨m₀, hm₀⟩ := Subtype.ext (one_smul G m₀)
  rw [← h1, orbitQuotientEquivTwistedConjClasses_mk_smul]
  have hunit : (⟨(1 : G)⁻¹ * F 1, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ 1).mp
      (by simpa using hm₀)⟩ : ↥(stabilizer G m₀)) = 1 := Subtype.ext (by simp)
  rw [hunit, MonoidHom.TwistedConjClasses.mk_one]

/-- `(MulAction.orbitQuotientEquivTwistedConjClasses ...).symm` sends the distinguished class `1` to
the orbit of the basepoint `m₀`. -/
@[simp, grind =]
theorem orbitQuotientEquivTwistedConjClasses_symm_one [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀) :
    (orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀).symm 1 =
      Quotient.mk (orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
        ⟨m₀, hm₀⟩ := by
  apply (orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀).injective
  rw [Equiv.apply_symm_apply, orbitQuotientEquivTwistedConjClasses_mk_self]

/-- **Quotient-descended Lang–Steinberg orbit bijection**: given an `F`-invariant normal subgroup
`H₀ ◁ stabilizer G m₀` such that every inner-twisted restriction of `F` to `H₀` has surjective Lang
map, the `fixedSubgroup F`-orbits on `fixedPointsSubMulAction F F_M hF_M` biject canonically with
`TwistedConjClasses (descendEnd H₀ ((stabilizer G m₀).restrictEnd F _) hH₀)`. -/
noncomputable def orbitQuotientEquivDescendEndTwistedConjClasses [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀)
    (H₀ : Subgroup ↥(stabilizer G m₀)) [H₀.Normal]
    (hH₀ : ∀ x ∈ H₀,
      ((stabilizer G m₀).restrictEnd F
        (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) x ∈ H₀)
    (hlangH₀ : ∀ w : ↥(stabilizer G m₀), Function.Surjective (MonoidHom.commutatorMap
      (H₀.restrictEnd
        (((MulAut.conj w).toMonoidHom).comp
          ((stabilizer G m₀).restrictEnd F
            (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp H₀ _ hH₀ w hx)))) :
    orbitRel.Quotient ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M) ≃
      MonoidHom.TwistedConjClasses
        (QuotientGroup.descendEnd H₀
          ((stabilizer G m₀).restrictEnd F
            (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) hH₀) :=
  (orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀).trans
    (QuotientGroup.twistedConjClassesEquivDescendEnd H₀ _ hH₀ hlangH₀)

/-- Structural unfolding equation for `MulAction.orbitQuotientEquivDescendEndTwistedConjClasses`. -/
theorem orbitQuotientEquivDescendEndTwistedConjClasses_def [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀)
    (H₀ : Subgroup ↥(stabilizer G m₀)) [H₀.Normal]
    (hH₀ : ∀ x ∈ H₀,
      ((stabilizer G m₀).restrictEnd F
        (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) x ∈ H₀)
    (hlangH₀ : ∀ w : ↥(stabilizer G m₀), Function.Surjective (MonoidHom.commutatorMap
      (H₀.restrictEnd
        (((MulAut.conj w).toMonoidHom).comp
          ((stabilizer G m₀).restrictEnd F
            (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp H₀ _ hH₀ w hx)))) :
    orbitQuotientEquivDescendEndTwistedConjClasses F F_M hF_M hlang hm₀ H₀ hH₀ hlangH₀ =
      (orbitQuotientEquivTwistedConjClasses F F_M hF_M hlang hm₀).trans
        (QuotientGroup.twistedConjClassesEquivDescendEnd H₀ _ hH₀ hlangH₀) :=
  rfl

/-- Evaluating `MulAction.orbitQuotientEquivDescendEndTwistedConjClasses` on the orbit of `g • m₀`
yields the descended twisted conjugacy class `[QuotientGroup.mk ⟨g⁻¹ * F g, _⟩]`. -/
@[simp, grind =]
theorem orbitQuotientEquivDescendEndTwistedConjClasses_mk_smul [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀)
    (H₀ : Subgroup ↥(stabilizer G m₀)) [H₀.Normal]
    (hH₀ : ∀ x ∈ H₀,
      ((stabilizer G m₀).restrictEnd F
        (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) x ∈ H₀)
    (hlangH₀ : ∀ w : ↥(stabilizer G m₀), Function.Surjective (MonoidHom.commutatorMap
      (H₀.restrictEnd
        (((MulAut.conj w).toMonoidHom).comp
          ((stabilizer G m₀).restrictEnd F
            (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp H₀ _ hH₀ w hx))))
    (g : G) (hg : g • m₀ ∈ fixedPointsSubMulAction F F_M hF_M) :
    orbitQuotientEquivDescendEndTwistedConjClasses F F_M hF_M hlang hm₀ H₀ hH₀ hlangH₀
        (Quotient.mk (orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
          ⟨g • m₀, hg⟩) =
      MonoidHom.TwistedConjClasses.mk
        (QuotientGroup.descendEnd H₀
          ((stabilizer G m₀).restrictEnd F
            (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) hH₀)
        (QuotientGroup.mk
          (⟨g⁻¹ * F g, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mp hg⟩ :
            ↥(stabilizer G m₀))) := by
  rw [orbitQuotientEquivDescendEndTwistedConjClasses_def, Equiv.trans_apply,
    orbitQuotientEquivTwistedConjClasses_mk_smul,
    QuotientGroup.twistedConjClassesEquivDescendEnd_mk]

/-- Evaluating `(MulAction.orbitQuotientEquivDescendEndTwistedConjClasses ...).symm` on
`[QuotientGroup.mk w]` produces the orbit of `g • m₀` for any `g : G` satisfying `g⁻¹ * F g = w`.
-/
theorem orbitQuotientEquivDescendEndTwistedConjClasses_symm_mk [IsPretransitive G M]
    (F : G →* G) (F_M : M → M) (hF_M : ∀ (g : G) (m : M), F_M (g • m) = F g • F_M m)
    (hlang : Function.Surjective (MonoidHom.commutatorMap F))
    {m₀ : M} (hm₀ : F_M m₀ = m₀)
    (H₀ : Subgroup ↥(stabilizer G m₀)) [H₀.Normal]
    (hH₀ : ∀ x ∈ H₀,
      ((stabilizer G m₀).restrictEnd F
        (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) x ∈ H₀)
    (hlangH₀ : ∀ w : ↥(stabilizer G m₀), Function.Surjective (MonoidHom.commutatorMap
      (H₀.restrictEnd
        (((MulAut.conj w).toMonoidHom).comp
          ((stabilizer G m₀).restrictEnd F
            (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)))
        (fun _ hx ↦ QuotientGroup.mem_normal_conj_comp H₀ _ hH₀ w hx))))
    (w : ↥(stabilizer G m₀)) {g : G} (hg : g⁻¹ * F g = (w : G)) :
    (orbitQuotientEquivDescendEndTwistedConjClasses F F_M hF_M hlang hm₀ H₀ hH₀ hlangH₀).symm
        (MonoidHom.TwistedConjClasses.mk
          (QuotientGroup.descendEnd H₀
            ((stabilizer G m₀).restrictEnd F
              (fun _ hh ↦ mem_stabilizer_map_of_fixed F F_M hF_M hm₀ hh)) hH₀)
          (QuotientGroup.mk w)) =
      Quotient.mk (orbitRel ↥(fixedSubgroup F) ↥(fixedPointsSubMulAction F F_M hF_M))
        ⟨g • m₀, (smul_mem_fixedPointsSubMulAction_iff F F_M hF_M hm₀ g).mpr
            (hg ▸ w.property)⟩ := by
  apply (orbitQuotientEquivDescendEndTwistedConjClasses F F_M hF_M hlang hm₀ H₀ hH₀
    hlangH₀).injective
  rw [Equiv.apply_symm_apply, orbitQuotientEquivDescendEndTwistedConjClasses_mk_smul]
  congr 2
  exact Subtype.ext hg.symm

end FixedPointsAndOrbit

section Witnesses

/-- Positive witness for `MulAction.exists_fixed_of_surjective_commutatorMap` and
`MulAction.orbitQuotientEquivTwistedConjClasses` on the nontrivial group `Multiplicative (ZMod 9)`
acting transitively on the nontrivial quotient `Multiplicative (ZMod 9) ⧸ N` (where `N` has order
`3`) with inversion endomorphism `invMonoidHom`: the Lang map is surjective, the stabilizer of
`1` is nontrivial, and the orbit quotient bijects with the twisted conjugacy classes of the
stabilizer. -/
theorem orbitQuotientEquivTwistedConjClasses_zmod_nine_witness :
    let G := Multiplicative (ZMod 9)
    let N : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 9))
    let F : G →* G := invMonoidHom
    let hN : ∀ x ∈ N, F x ∈ N := fun _ hx ↦ inv_mem hx
    let F_M : G ⧸ N → G ⧸ N := QuotientGroup.descendEnd N F hN
    Nontrivial G ∧
      Nontrivial (G ⧸ N) ∧
      Function.Surjective (MonoidHom.commutatorMap F) ∧
      (∃ m : G ⧸ N, F_M m = m) ∧
      stabilizer G (1 : G ⧸ N) ≠ ⊥ := by
  intro G N F hN F_M
  have hF_M : ∀ (g : G) (m : G ⧸ N), F_M (g • m) = F g • F_M m := by
    intro g m
    induction m using QuotientGroup.induction_on with
    | H x =>
      change F_M (QuotientGroup.mk (g * x)) = QuotientGroup.mk (F g) * F_M (QuotientGroup.mk x)
      simp only [F_M, QuotientGroup.descendEnd_mk, map_mul, QuotientGroup.mk_mul]
  have hlang : Function.Surjective (MonoidHom.commutatorMap F) := by
    have hfpf : MonoidHom.FixedPointFree F := by
      have key : ∀ a : ZMod 9, -a = a → a = 0 := by decide
      intro g hg
      exact Multiplicative.toAdd.injective
        (key (Multiplicative.toAdd g) (congrArg Multiplicative.toAdd hg))
    exact hfpf.commutatorMap_surjective
  have hntG : Nontrivial G := ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩
  have hntQ : Nontrivial (G ⧸ N) := by
    refine ⟨1, QuotientGroup.mk (Multiplicative.ofAdd 1), ?_⟩
    intro h
    have hmem : Multiplicative.ofAdd (1 : ZMod 9) ∈ N :=
      (QuotientGroup.eq_one_iff _).mp h.symm
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have hmod : (k : ZMod 9) * 3 = 1 := by
      have hadd := congrArg Multiplicative.toAdd hk
      simpa [mul_comm] using hadd
    have hzero : ((k : ZMod 9) * 3) * 3 = 1 * 3 := congrArg (· * (3 : ZMod 9)) hmod
    have h3 : (3 : ZMod 9) * 3 = 0 := by decide
    rw [mul_assoc, h3, mul_zero, one_mul] at hzero
    exact absurd hzero (by decide)
  have hstab_ne : stabilizer G (1 : G ⧸ N) ≠ ⊥ := by
    intro hbot
    have hmem : Multiplicative.ofAdd (3 : ZMod 9) ∈ stabilizer G (1 : G ⧸ N) := by
      rw [mem_stabilizer_iff]
      change (QuotientGroup.mk (Multiplicative.ofAdd (3 : ZMod 9)) : G ⧸ N) * 1 = 1
      rw [mul_one, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers _
    have h1 : Multiplicative.ofAdd (3 : ZMod 9) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  exact ⟨hntG, hntQ, hlang,
    exists_fixed_of_surjective_commutatorMap F F_M hF_M hlang, hstab_ne⟩

/-- Sharpness witness for `MulAction.exists_fixed_of_surjective_commutatorMap`: on the nontrivial
group `Multiplicative ℤ` with `F = MonoidHom.id _`, acting transitively on itself by left
multiplication, translation `F_M m = Multiplicative.ofAdd 1 * m` is `F`-compatible yet has no fixed
point, showing that surjectivity of `MonoidHom.commutatorMap F` cannot be dropped. -/
theorem not_exists_fixed_without_surjective_commutatorMap_witness :
    let G := Multiplicative ℤ
    let F : G →* G := MonoidHom.id G
    let F_M : G → G := fun m ↦ Multiplicative.ofAdd 1 * m
    Nontrivial G ∧
      (∀ (g m : G), F_M (g • m) = F g • F_M m) ∧
      ¬ Function.Surjective (MonoidHom.commutatorMap F) ∧
      ¬ ∃ m : G, F_M m = m := by
  intro G F F_M
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩,
    fun g m ↦ mul_left_comm _ _ _, ?_, ?_⟩
  · intro hsurj
    obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd 1)
    simp only [F, MonoidHom.commutatorMap_apply, MonoidHom.id_apply, div_self'] at hg
    exact absurd (congrArg Multiplicative.toAdd hg) (by decide)
  · rintro ⟨m, hm⟩
    have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 := mul_eq_right.mp hm
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end Witnesses

end MulAction
