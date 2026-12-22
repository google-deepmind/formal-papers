module

public import PaperLib.GroupTheory.Monoid.Rewriting.SignedMonoid
public import PaperLib.GroupTheory.Semigroup.InversePresentation
public import PaperLib.GroupTheory.Semigroup.ReesQuotient

import Mathlib.Data.List.Infix

/-!
# Unit Generation, Maximal Group Quotients, and $E$-Unitary Embeddings for Special Inverse Monoids

Reusable structural API for inverse monoids and special inverse monoids
$\mathrm{Inv}\langle A \mid W = 1 \rangle$, bridging signed-word rewriting (`SignedMonoid`) with
inverse presentations (`InversePresentation`), right-unit cancellation, maximal group quotients,
Ivanov–Margolis–Meakin unit generation, and $E$-unitary embeddings together with sharpness
counterexamples:

1. **Signed-word bridges and $E$-unitary quotient criteria**: compatibility between
   `FreeMonoid.signedStar` / `PaperLib.FreeMonoid.wordInv` and `FreeMonoid.signedToFreeGroup` /
   `PaperLib.FreeMonoid.toFreeGroup`, middle-idempotent insertion
   (`InverseSemigroup.mul_idem_mid_mem_idempotents`), $E$-unitarity of quotients by congruences
   contained in $\sigma$ (`InverseSemigroup.isEUnitary_quotient_of_le_minGroupCon`), and
   $E$-unitarity of free inverse monoids (`FreeInverseMonoid.isEUnitary`).
2. **Right-unit cancellation, ideal structure, and free-group reduction**: uniqueness of two-sided
   inverses (`InverseMonoid.eq_star_of_mul_eq_one`), right-unit cancellation, two-sided ideal
   structure of $R(M) \setminus U(M)$ inside $R(M)$
   (`InverseMonoid.isTwoSidedIdeal_rightUnit_sdiff_units`), invariance of `evalSignedWord` under
   free-group cancellation rewrites on right units and units, and injectivity of
   `mkMaxGroupQuotient` on Green $\mathcal{R}$-classes, right units, and units of $E$-unitary
   inverse monoids.
3. **Special inverse monoid presentations, unit generation, and sharpness witnesses**: presentation
   congruence equivalences (`SpecialInverseMonoid.equivOfConEq`), canonical maximal-group-quotient
   isomorphism onto `PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' W)`
   (`SpecialInverseMonoid.maxGroupQuotientMulEquiv`), generation and finite generation (`FG`) of
   right units and units by relator prefixes (`SpecialInverseMonoid.units_eq_closure_unit_prefixes`,
   `SpecialInverseMonoid.fg_units_of_finite`), $E$-unitary maximal-group-quotient embeddings, and
   non-$E$-unitary witnesses (`SpecialInverseMonoid.not_isEUnitary_abaInv`,
   `SpecialInverseMonoid.not_isEUnitary_twoRelator_cyclicallyReduced`).

## Main declarations

- `FreeMonoid.signedStar_eq_wordInv`, `FreeMonoid.signedToFreeGroup_eq_toFreeGroup`,
  `FreeMonoid.signedToFreeGroup_apply`, `FreeMonoid.coe_signedToFreeGroup_eq_toFreeGroup`,
  `FreeInverseMonoid.evalSignedWord_wordInv`.
- `InverseSemigroup.mul_idem_mid_mem_idempotents`,
  `InverseSemigroup.isEUnitary_quotient_of_le_minGroupCon`, `FreeInverseMonoid.isEUnitary`.
- `InverseMonoid.ofGroup`, `InverseMonoid.eq_star_of_mul_eq_one`,
  `InverseMonoid.star_eq_of_mul_eq_one`,
  `InverseMonoid.mul_mul_star_eq_of_mem_rightUnitSubmonoid`,
  `InverseMonoid.mul_mul_star_mul_eq_of_mem_rightUnitSubmonoid`,
  `InverseMonoid.isUnit_left_and_right_of_mul_rightUnitSubmonoid`,
  `InverseMonoid.isTwoSidedIdeal_rightUnit_sdiff_units`,
  `InverseMonoid.evalSignedWord_eq_of_rewriteStep_freeGroupCancelRel`,
  `InverseMonoid.evalSignedWord_eq_of_rewritesTo_freeGroupCancelRel`,
  `InverseMonoid.evalSignedWord_toWord_eq_of_mem_rightUnitSubmonoid`,
  `InverseMonoid.evalSignedWord_toWord_eq_of_isUnit`,
  `InverseMonoid.mkMaxGroupQuotient_injOn_greenR`,
  `InverseMonoid.mkMaxGroupQuotient_injOn_rightUnitSubmonoid`,
  `InverseMonoid.mkMaxGroupQuotient_units_injective`.
- `SpecialInverseMonoid.conGen_specialInverseRel_eq`, `SpecialInverseMonoid.equivOfConEq`,
  `SpecialInverseMonoid.toPresentedGroupHom`, `SpecialInverseMonoid.maxGroupQuotientMulEquiv`,
  `SpecialInverseMonoid.prefixImages`, `SpecialInverseMonoid.unitPrefixImages`,
  `SpecialInverseMonoid.rightUnitSubmonoid_eq_closure_prefixImages`,
  `SpecialInverseMonoid.units_submonoid_eq_closure_unit_prefixes`,
  `SpecialInverseMonoid.units_eq_closure_unit_prefixes`,
  `SpecialInverseMonoid.fg_rightUnitSubmonoid_of_finite`,
  `SpecialInverseMonoid.fg_units_of_finite`,
  `SpecialInverseMonoid.toPresentedGroupHom_injOn_rightUnitSubmonoid`,
  `SpecialInverseMonoid.toPresentedGroupHom_units_injective`,
  `SpecialInverseMonoid.not_isEUnitary_abaInv`,
  `SpecialInverseMonoid.not_isEUnitary_twoRelator_cyclicallyReduced`.

## Source correspondence

- S. V. Ivanov, S. W. Margolis, and J. C. Meakin (2001), *On one-relator inverse monoids and
  one-relator groups*, J. Pure Appl. Algebra 159, 83–111, Proposition 4.2.
- R. D. Gray (2020), *Undecidability of the word problem for one-relator inverse monoid via
  right-angled Artin subgroups of one-relator groups*, Invent. Math. 219, 987–1008, Lemma 3.1
  and Corollary 3.2.

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### 1. Signed-Word Bridges, Quotient $E$-Unitarity, and Free Inverse Monoids -/

namespace FreeMonoid
variable {α : Type u}

/-- `FreeMonoid.signedStar` and `PaperLib.FreeMonoid.wordInv` coincide definitionally on signed
words. -/
theorem signedStar_eq_wordInv (w : FreeMonoid (α × Bool)) :
    w.signedStar = PaperLib.FreeMonoid.wordInv w := rfl

/-- `FreeMonoid.signedToFreeGroup` and `PaperLib.FreeMonoid.toFreeGroup` agree as monoid
homomorphisms. -/
theorem signedToFreeGroup_eq_toFreeGroup :
    (signedToFreeGroup : FreeMonoid (α × Bool) →* FreeGroup α) =
      PaperLib.FreeMonoid.toFreeGroup := by
  ext ⟨a, b⟩; cases b <;> rfl

/-- Pointwise agreement of `FreeMonoid.signedToFreeGroup` and `PaperLib.FreeMonoid.toFreeGroup`. -/
theorem signedToFreeGroup_apply (w : FreeMonoid (α × Bool)) :
    w.signedToFreeGroup = PaperLib.FreeMonoid.toFreeGroup w :=
  DFunLike.congr_fun signedToFreeGroup_eq_toFreeGroup w

/-- Function-level equality between `FreeMonoid.signedToFreeGroup` and
`PaperLib.FreeMonoid.toFreeGroup`. -/
theorem coe_signedToFreeGroup_eq_toFreeGroup :
    (signedToFreeGroup : FreeMonoid (α × Bool) → FreeGroup α) =
      PaperLib.FreeMonoid.toFreeGroup :=
  funext signedToFreeGroup_apply

end FreeMonoid

namespace InverseSemigroup

/-- Inserting an idempotent `e` between factors of an idempotent product `a * b` in an inverse
semigroup yields an idempotent `a * e * b`. -/
theorem mul_idem_mid_mem_idempotents {S : Type*} [InverseSemigroup S] {a b e : S}
    (he : e ∈ idempotents S) (hab : a * b ∈ idempotents S) :
    a * e * b ∈ idempotents S := by
  have hcomm : (star a * a) * e = e * (star a * a) :=
    comm_of_idempotent (star_mul_self_mem_idempotents a) he
  have hconj : a * e * star a ∈ idempotents S := by
    rw [mem_idempotents_iff]
    calc (a * e * star a) * (a * e * star a)
        = a * (e * ((star a * a) * e)) * star a := by simp only [mul_assoc]
      _ = a * ((e * e) * (star a * a)) * star a := by rw [hcomm]; simp only [mul_assoc]
      _ = (a * star a * a) * e * star a := by
          rw [mem_idempotents_iff.mp he, ← hcomm]; simp only [mul_assoc]
      _ = a * e * star a := by rw [InverseSemigroup.mul_star_mul_self]
  have hprod : (a * e * star a) * (a * b) = a * e * b := by
    calc (a * e * star a) * (a * b)
        = a * (e * (star a * a)) * b := by simp only [mul_assoc]
      _ = (a * star a * a) * e * b := by rw [← hcomm]; simp only [mul_assoc]
      _ = a * e * b := by rw [InverseSemigroup.mul_star_mul_self]
  exact hprod ▸ mul_mem_idempotents hconj hab

/-- If `S` is an $E$-unitary inverse semigroup and `c : Con S` is contained in the minimum group
congruence `minGroupCon S`, then the quotient inverse semigroup `c.Quotient` is $E$-unitary. -/
theorem isEUnitary_quotient_of_le_minGroupCon {S : Type*} [InverseSemigroup S]
    (hE : Semigroup.IsEUnitary S) {c : Con S} (hc : c ≤ minGroupCon S) :
    Semigroup.IsEUnitary c.Quotient := by
  rw [Semigroup.isEUnitary_iff]
  intro qe qs hqe hqes
  obtain ⟨e, he, rfl⟩ := (Con.mem_idempotents_quotient_iff c).mp (mem_idempotents_iff.mpr hqe.eq)
  induction qs using Con.induction_on with
  | _ s =>
    have hqes' : ((e * s : S) : c.Quotient) ∈ idempotents c.Quotient :=
      mem_idempotents_iff.mpr hqes.eq
    obtain ⟨f, hf, hces⟩ := (Con.mem_idempotents_quotient_iff c).mp hqes'
    have hpure : (minGroupCon S).IsIdempotentPure := (isIdempotentPure_minGroupCon_iff S).mpr hE
    have hes : e * s ∈ idempotents S := hpure (hc (c.eq.mp hces.symm)) hf
    have hs : s ∈ idempotents S :=
      mem_idempotents_iff.mpr
        ((Semigroup.isEUnitary_iff.mp hE (mem_idempotents_iff.mp he)
          (mem_idempotents_iff.mp hes)).eq)
    exact mem_idempotents_iff.mp ((Con.mem_idempotents_quotient_iff c).mpr ⟨s, hs, rfl⟩)

end InverseSemigroup

namespace FreeInverseMonoid

/-- `FreeInverseMonoid.evalSignedWord f` intertwines `PaperLib.FreeMonoid.wordInv` with `star`. -/
theorem evalSignedWord_wordInv {α : Type u} {M : Type v} [Monoid M] [StarMul M]
    (f : α → M) (w : FreeMonoid (α × Bool)) :
    evalSignedWord f (PaperLib.FreeMonoid.wordInv w) = star (evalSignedWord f w) :=
  evalSignedWord_signedStar f w

/-- Every free inverse monoid `FreeInverseMonoid α` is $E$-unitary. -/
theorem isEUnitary (α : Type u) : Semigroup.IsEUnitary (FreeInverseMonoid α) := by
  have hstep : ∀ {u v : List (α × Bool)}, FreeGroup.Red.Step u v →
      mk (FreeMonoid.ofList v) ∈ InverseSemigroup.idempotents (FreeInverseMonoid α) →
      mk (FreeMonoid.ofList u) ∈ InverseSemigroup.idempotents (FreeInverseMonoid α) :=
    fun hs hv ↦ by
      rcases hs with @⟨p, q, x, b⟩
      have hsplit : FreeMonoid.ofList (p ++ (x, b) :: (x, !b) :: q) =
          FreeMonoid.ofList p * (FreeMonoid.of (x, b) * (FreeMonoid.of (x, b)).signedStar) *
            FreeMonoid.ofList q := FreeMonoid.ext (by simp [FreeMonoid.signedStar_of])
      have hpq : FreeMonoid.ofList (p ++ q) = FreeMonoid.ofList p * FreeMonoid.ofList q :=
        FreeMonoid.ext (by simp)
      rw [hpq, map_mul] at hv
      rw [hsplit, map_mul, map_mul, map_mul, ← star_mk]
      exact InverseSemigroup.mul_idem_mid_mem_idempotents
        (InverseSemigroup.mul_star_self_mem_idempotents _) hv
  have hred : ∀ {L₁ L₂ : List (α × Bool)}, FreeGroup.Red L₁ L₂ →
      mk (FreeMonoid.ofList L₂) ∈ InverseSemigroup.idempotents (FreeInverseMonoid α) →
      mk (FreeMonoid.ofList L₁) ∈ InverseSemigroup.idempotents (FreeInverseMonoid α) :=
    fun hr ↦ by
      induction hr with
      | refl => exact id
      | tail _ hs ih => exact fun h2 ↦ ih (hstep hs h2)
  rw [Semigroup.isEUnitary_iff]; intro e s he hes
  obtain ⟨w, rfl⟩ := surjective_mk s
  have he1 : toFreeGroup e = 1 := mul_left_cancel ((map_mul toFreeGroup e e).symm.trans
    ((congrArg toFreeGroup he.eq).trans (mul_one _).symm))
  have hes1 : toFreeGroup (e * mk w) = 1 := mul_left_cancel ((map_mul toFreeGroup _ _).symm.trans
    ((congrArg toFreeGroup hes.eq).trans (mul_one _).symm))
  have hw1 : w.signedToFreeGroup = 1 := by
    rw [map_mul, he1, one_mul, toFreeGroup_mk] at hes1; exact hes1
  classical
  have h1 : FreeGroup.reduce w.toList = [] := by
    rw [← FreeGroup.toWord_mk, ← FreeMonoid.signedToFreeGroup_def, hw1, FreeGroup.toWord_one]
  exact InverseSemigroup.mem_idempotents_iff.mp <| by
    simpa only [FreeMonoid.ofList_toList] using hred (h1 ▸ FreeGroup.reduce.red)
      (InverseSemigroup.mem_idempotents_iff.mpr (by simp))

end FreeInverseMonoid

/-! ### 2. Right-Unit Cancellation, Ideal Structure, and $E$-Unitary Injectivity -/

namespace InverseMonoid

/-- Canonical `InverseMonoid` structure on any group `G` via `star g = g⁻¹`. -/
@[instance_reducible]
def ofGroup (G : Type*) [Group G] : InverseMonoid G :=
  { (inferInstance : Monoid G), InverseSemigroup.ofGroup G with }

section RightUnitsAndMaxGroupQuotient
variable {M : Type*} [InverseMonoid M]

/-- In any inverse monoid, `x * y = 1` uniquely forces `y = star x`. -/
theorem eq_star_of_mul_eq_one {x y : M} (h : x * y = 1) : y = star x :=
  (InverseSemigroup.isSemigroupInverse_iff_eq_star x y).mp
    ⟨by rw [h, one_mul], by rw [mul_assoc, h, mul_one]⟩

/-- In any inverse monoid, `x * y = 1` uniquely forces `star y = x`. -/
theorem star_eq_of_mul_eq_one {x y : M} (h : x * y = 1) : star y = x := by
  rw [eq_star_of_mul_eq_one h, star_star]

/-- Right-unit cancellation: if `s * x` is right-invertible in an inverse monoid `M`, then
`s * x * star x = s`. -/
theorem mul_mul_star_eq_of_mem_rightUnitSubmonoid {s x : M}
    (h : s * x ∈ Monoid.rightUnitSubmonoid M) : s * x * star x = s := by
  simpa only [mul_assoc] using
    mul_mul_star_eq_left_of_mem_rightUnitSubmonoid (Monoid.mem_rightUnitSubmonoid_of_mul_right h) h

/-- Middle idempotent cancellation on right-invertible elements: if `s * x * star x * t` is
right-invertible in an inverse monoid `M`, then `s * x * star x * t = s * t`. -/
theorem mul_mul_star_mul_eq_of_mem_rightUnitSubmonoid {s t x : M}
    (h : s * x * star x * t ∈ Monoid.rightUnitSubmonoid M) : s * x * star x * t = s * t := by
  rw [mul_mul_star_eq_of_mem_rightUnitSubmonoid
    (Monoid.mem_rightUnitSubmonoid_of_mul_right (Monoid.mem_rightUnitSubmonoid_of_mul_right h))]

/-- If `x, y ∈ Monoid.rightUnitSubmonoid M` have a unit product `x * y`, then both `x` and `y` are
units of `M`. -/
theorem isUnit_left_and_right_of_mul_rightUnitSubmonoid {x y : M}
    (hx : x ∈ Monoid.rightUnitSubmonoid M) (hy : y ∈ Monoid.rightUnitSubmonoid M)
    (hxy : IsUnit (x * y)) : IsUnit x ∧ IsUnit y := by
  obtain ⟨u, hu⟩ := hxy
  have hy_right : y * star y = 1 := Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hy
  have hy_inv_eq : (u⁻¹ : Mˣ) * x = star y :=
    (star_eq_of_mul_eq_one (by rw [mul_assoc, ← hu, Units.inv_mul])).symm
  have hx_right : x * star x = 1 := Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hx
  have hx_inv_eq : y * (u⁻¹ : Mˣ) = star x :=
    (star_eq_of_mul_eq_one (by rw [mul_assoc, hy_inv_eq, hy_right])).symm
  exact ⟨⟨⟨x, star x, hx_right, by rw [← hx_inv_eq, mul_assoc, hy_inv_eq, hy_right]⟩, rfl⟩,
    ⟨⟨y, star y, hy_right, by rw [← hy_inv_eq, mul_assoc, ← hu, Units.inv_mul]⟩, rfl⟩⟩

/-- In any inverse monoid `M`, the non-unit right units `R(M) \ U(M)` form a two-sided ideal of the
right-unit submonoid `Monoid.rightUnitSubmonoid M`. -/
theorem isTwoSidedIdeal_rightUnit_sdiff_units :
    Semigroup.IsTwoSidedIdeal ({x : Monoid.rightUnitSubmonoid M | ¬ IsUnit (x : M)}) := by
  rw [Semigroup.isTwoSidedIdeal_iff]
  exact ⟨fun s x hx hunit ↦ hx
      (isUnit_left_and_right_of_mul_rightUnitSubmonoid s.property x.property hunit).2,
    fun x s hx hunit ↦ hx
        (isUnit_left_and_right_of_mul_rightUnitSubmonoid x.property s.property hunit).1⟩

/-- One-step free-group cancellation preserves `FreeInverseMonoid.evalSignedWord f` on words
evaluating into `Monoid.rightUnitSubmonoid M`. -/
theorem evalSignedWord_eq_of_rewriteStep_freeGroupCancelRel {α : Type u} (f : α → M)
    {u v : FreeMonoid (α × Bool)}
    (hu : FreeInverseMonoid.evalSignedWord f u ∈ Monoid.rightUnitSubmonoid M)
    (hstep : PaperLib.FreeMonoid.RewriteStep (PaperLib.FreeMonoid.freeGroupCancelRel α) u v) :
    FreeInverseMonoid.evalSignedWord f u = FreeInverseMonoid.evalSignedWord f v := by
  rcases PaperLib.FreeMonoid.rewriteStep_iff.mp hstep with ⟨p, q, l, r, hlr, rfl, rfl⟩
  rcases PaperLib.FreeMonoid.freeGroupCancelRel_iff.mp hlr with ⟨rfl, a, rfl⟩
  have ha :
      FreeInverseMonoid.evalSignedWord f (FreeMonoid.of (PaperLib.FreeMonoid.signedInv a)) =
      star (FreeInverseMonoid.evalSignedWord f (FreeMonoid.of a)) := by
    rw [← PaperLib.FreeMonoid.wordInv_of, FreeInverseMonoid.evalSignedWord_wordInv]
  simpa only [FreeInverseMonoid.evalSignedWord_mul, FreeInverseMonoid.evalSignedWord_one,
    mul_one, ha, mul_assoc] using
    mul_mul_star_mul_eq_of_mem_rightUnitSubmonoid
      (s := FreeInverseMonoid.evalSignedWord f p)
      (t := FreeInverseMonoid.evalSignedWord f q)
      (x := FreeInverseMonoid.evalSignedWord f (FreeMonoid.of a))
      (by simpa only [FreeInverseMonoid.evalSignedWord_mul, ha, mul_assoc] using hu)

/-- Multi-step free-group cancellation preserves `FreeInverseMonoid.evalSignedWord f` on words
evaluating into `Monoid.rightUnitSubmonoid M`. -/
theorem evalSignedWord_eq_of_rewritesTo_freeGroupCancelRel {α : Type u} (f : α → M)
    {u v : FreeMonoid (α × Bool)}
    (hu : FreeInverseMonoid.evalSignedWord f u ∈ Monoid.rightUnitSubmonoid M)
    (hred : PaperLib.FreeMonoid.RewritesTo (PaperLib.FreeMonoid.freeGroupCancelRel α) u v) :
    FreeInverseMonoid.evalSignedWord f u = FreeInverseMonoid.evalSignedWord f v := by
  rw [PaperLib.FreeMonoid.rewritesTo_iff_reflTransGen] at hred
  induction hred with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (evalSignedWord_eq_of_rewriteStep_freeGroupCancelRel f (ih ▸ hu) hstep)

/-- Free-group reduction of a signed word representing a right-invertible element of an inverse
monoid `M` evaluates to the same element of `M`. -/
theorem evalSignedWord_toWord_eq_of_mem_rightUnitSubmonoid {α : Type u} [DecidableEq α]
    (f : α → M) {w : FreeMonoid (α × Bool)}
    (hw : FreeInverseMonoid.evalSignedWord f w ∈ Monoid.rightUnitSubmonoid M) :
    FreeInverseMonoid.evalSignedWord f
        (FreeMonoid.ofList (PaperLib.FreeMonoid.toFreeGroup w).toWord) =
      FreeInverseMonoid.evalSignedWord f w := by
  have hred : PaperLib.FreeMonoid.RewritesTo (PaperLib.FreeMonoid.freeGroupCancelRel α) w
      (FreeMonoid.ofList (PaperLib.FreeMonoid.toFreeGroup w).toWord) := by
    rw [PaperLib.FreeMonoid.rewritesTo_freeGroupCancelRel_iff_red, FreeMonoid.toList_ofList,
      ← FreeMonoid.ofList_toList w, PaperLib.FreeMonoid.toFreeGroup_ofList, FreeGroup.toWord_mk]
    exact FreeGroup.reduce.red
  exact (evalSignedWord_eq_of_rewritesTo_freeGroupCancelRel f hw hred).symm

/-- Free-group reduction of a signed word representing a unit of an inverse monoid `M` evaluates
to the same element of `M`. -/
theorem evalSignedWord_toWord_eq_of_isUnit {α : Type u} [DecidableEq α] (f : α → M)
    {w : FreeMonoid (α × Bool)} (hw : IsUnit (FreeInverseMonoid.evalSignedWord f w)) :
    FreeInverseMonoid.evalSignedWord f
        (FreeMonoid.ofList (PaperLib.FreeMonoid.toFreeGroup w).toWord) =
      FreeInverseMonoid.evalSignedWord f w := by
  obtain ⟨u, hu⟩ := hw
  exact evalSignedWord_toWord_eq_of_mem_rightUnitSubmonoid f
    (Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
      ⟨(u⁻¹ : Mˣ), by rw [← hu, Units.mul_inv]⟩)

/-- In an $E$-unitary inverse monoid `M`, the maximal group quotient map `mkMaxGroupQuotient` is
injective on every Green $\mathcal{R}$-class. -/
theorem mkMaxGroupQuotient_injOn_greenR (hE : Semigroup.IsEUnitary M) (a : M) :
    Set.InjOn (InverseSemigroup.mkMaxGroupQuotient (S := M)) {x : M | Semigroup.GreenR x a} := by
  intro x hx y hy hxy
  have hxx : x * star x = y * star y :=
    InverseSemigroup.greenR_iff_mul_star_eq.mp (hx.trans hy.symm)
  have hcompat : InverseSemigroup.AreCompatible x y :=
    InverseSemigroup.isIdempotentPure_iff_le_areCompatible.mp
      ((InverseSemigroup.isIdempotentPure_minGroupCon_iff M).mpr hE)
      (InverseSemigroup.mkMaxGroupQuotient_eq_iff.mp hxy)
  have hyx : star y * x = star x * y := by
    simpa only [star_mul, star_star] using
      InverseSemigroup.star_eq_self_of_mem_idempotents hcompat.1
  calc x = x * star x * x := (InverseSemigroup.mul_star_mul_self x).symm
    _ = y * (star x * y) := by rw [hxx, mul_assoc, hyx]
    _ = y * ((star x * y) * (star x * y)) := by
        rw [InverseSemigroup.mem_idempotents_iff.mp hcompat.1]
    _ = (y * star y * x) * (star x * y) := by rw [← hyx]; simp only [mul_assoc]
    _ = (x * star x * x) * (star x * y) := by rw [hxx]
    _ = y := by
        rw [InverseSemigroup.mul_star_mul_self x, ← mul_assoc, hxx,
          InverseSemigroup.mul_star_mul_self y]

/-- In an $E$-unitary inverse monoid `M`, `mkMaxGroupQuotient` is injective on
`Monoid.rightUnitSubmonoid M`. -/
theorem mkMaxGroupQuotient_injOn_rightUnitSubmonoid (hE : Semigroup.IsEUnitary M) :
    Set.InjOn (InverseSemigroup.mkMaxGroupQuotient (S := M))
      (Monoid.rightUnitSubmonoid M : Set M) :=
  mkMaxGroupQuotient_injOn_greenR hE 1

/-- In an $E$-unitary inverse monoid `M`, `mkMaxGroupQuotient` is injective on `Mˣ`. -/
theorem mkMaxGroupQuotient_units_injective (hE : Semigroup.IsEUnitary M) :
    Function.Injective (fun u : Mˣ ↦ InverseSemigroup.mkMaxGroupQuotient (u : M)) := by
  intro u v huv
  exact Units.ext (mkMaxGroupQuotient_injOn_rightUnitSubmonoid hE
    (Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨(u⁻¹ : Mˣ), Units.mul_inv u⟩)
    (Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨(v⁻¹ : Mˣ), Units.mul_inv v⟩) huv)

end RightUnitsAndMaxGroupQuotient

end InverseMonoid

/-! ### 3. Special Inverse Monoid Presentations, Unit Generation, and Sharpness Witnesses -/

namespace SpecialInverseMonoid

section PresentationAndMaxGroupQuotient
variable {α : Type u}

/-- `SpecialInverseMonoid.mkWord W` intertwines `PaperLib.FreeMonoid.wordInv` with `star`. -/
theorem mkWord_wordInv (W : Set (FreeMonoid (α × Bool))) (w : FreeMonoid (α × Bool)) :
    mkWord W (PaperLib.FreeMonoid.wordInv w) = star (mkWord W w) := rfl

/-- Evaluating signed words along `SpecialInverseMonoid.of W` coincides with `mkWord W`. -/
theorem evalSignedWordHom_of (W : Set (FreeMonoid (α × Bool))) :
    FreeInverseMonoid.evalSignedWordHom (of W) = mkWord W := by
  ext ⟨a, b⟩; cases b <;> rfl

/-- Pointwise evaluation of `FreeInverseMonoid.evalSignedWord (of W)` equals `mkWord W`. -/
theorem evalSignedWord_of (W : Set (FreeMonoid (α × Bool))) (w : FreeMonoid (α × Bool)) :
    FreeInverseMonoid.evalSignedWord (of W) w = mkWord W w :=
  DFunLike.congr_fun (evalSignedWordHom_of W) w

/-- Mutual vanishing of defining relator sets in `SpecialInverseMonoid` yields equality of the
generated congruences `conGen (specialInverseRel _)`. -/
theorem conGen_specialInverseRel_eq {W₁ W₂ : Set (FreeMonoid (α × Bool))}
    (h₁₂ : ∀ w ∈ W₁, mkWord W₂ w = 1) (h₂₁ : ∀ w ∈ W₂, mkWord W₁ w = 1) :
    conGen (specialInverseRel W₁) = conGen (specialInverseRel W₂) := by
  apply le_antisymm
  · refine Con.conGen_le.mpr fun u v ⟨w, hw, hu, hv⟩ ↦ ?_
    subst hu hv
    exact (PresentedInverseMonoid.mk_eq_mk_iff (specialInverseRel W₂)).mp (h₁₂ w hw)
  · refine Con.conGen_le.mpr fun u v ⟨w, hw, hu, hv⟩ ↦ ?_
    subst hu hv
    exact (PresentedInverseMonoid.mk_eq_mk_iff (specialInverseRel W₁)).mp (h₂₁ w hw)

private lemma evalSignedWord_of_eq_one_of_conGen_le {W₁ W₂ : Set (FreeMonoid (α × Bool))}
    (hle : conGen (specialInverseRel W₁) ≤ conGen (specialInverseRel W₂)) :
    ∀ w ∈ W₁, FreeInverseMonoid.evalSignedWord (of W₂) w = 1 := fun w hw ↦ by
  rw [evalSignedWord_of]
  change PresentedInverseMonoid.mk (specialInverseRel W₂) (FreeInverseMonoid.mk w) =
    PresentedInverseMonoid.mk (specialInverseRel W₂) 1
  rw [PresentedInverseMonoid.mk_eq_mk_iff]
  exact hle (ConGen.Rel.of _ _ ⟨w, hw, rfl, rfl⟩)

/-- Two relator sets generating the same congruence on `FreeInverseMonoid α` yield canonically
isomorphic special inverse monoids. -/
def equivOfConEq {W₁ W₂ : Set (FreeMonoid (α × Bool))}
    (h : conGen (specialInverseRel W₁) = conGen (specialInverseRel W₂)) :
    SpecialInverseMonoid W₁ ≃* SpecialInverseMonoid W₂ :=
  MonoidHom.toMulEquiv
    (lift W₁ (f := of W₂) (evalSignedWord_of_eq_one_of_conGen_le h.le))
    (lift W₂ (f := of W₁) (evalSignedWord_of_eq_one_of_conGen_le h.ge))
    (hom_ext W₁ fun _ ↦ rfl) (hom_ext W₂ fun _ ↦ rfl)

@[simp, grind =]
theorem equivOfConEq_mkWord {W₁ W₂ : Set (FreeMonoid (α × Bool))}
    (h : conGen (specialInverseRel W₁) = conGen (specialInverseRel W₂))
    (w : FreeMonoid (α × Bool)) :
    equivOfConEq h (mkWord W₁ w) = mkWord W₂ w := by
  change lift W₁ (f := of W₂) (evalSignedWord_of_eq_one_of_conGen_le h.le) (mkWord W₁ w) =
    mkWord W₂ w
  rw [lift_mkWord, evalSignedWord_of]

@[simp, grind =]
theorem equivOfConEq_symm_mkWord {W₁ W₂ : Set (FreeMonoid (α × Bool))}
    (h : conGen (specialInverseRel W₁) = conGen (specialInverseRel W₂))
    (w : FreeMonoid (α × Bool)) :
    (equivOfConEq h).symm (mkWord W₂ w) = mkWord W₁ w := by
  change lift W₂ (f := of W₁) (evalSignedWord_of_eq_one_of_conGen_le h.ge) (mkWord W₂ w) =
    mkWord W₁ w
  rw [lift_mkWord, evalSignedWord_of]

@[simp, grind =]
theorem equivOfConEq_of {W₁ W₂ : Set (FreeMonoid (α × Bool))}
    (h : conGen (specialInverseRel W₁) = conGen (specialInverseRel W₂)) (a : α) :
    equivOfConEq h (of W₁ a) = of W₂ a :=
  equivOfConEq_mkWord h (FreeMonoid.of (a, true))

@[simp, grind =]
theorem equivOfConEq_symm_of {W₁ W₂ : Set (FreeMonoid (α × Bool))}
    (h : conGen (specialInverseRel W₁) = conGen (specialInverseRel W₂)) (a : α) :
    (equivOfConEq h).symm (of W₂ a) = of W₁ a :=
  equivOfConEq_symm_mkWord h (FreeMonoid.of (a, true))

private lemma toPresentedGroupHom_rel (W : Set (FreeMonoid (α × Bool))) :
    ∀ w ∈ W,
      FreeGroup.lift (PresentedGroup.of (rels := PaperLib.FreeMonoid.toFreeGroup '' W))
        w.signedToFreeGroup = 1 := fun w hw ↦ by
  have hcomp :
      FreeGroup.lift (PresentedGroup.of (rels := PaperLib.FreeMonoid.toFreeGroup '' W)) =
        PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' W) :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  rw [hcomp, FreeMonoid.signedToFreeGroup_apply]
  exact PresentedGroup.one_of_mem ⟨w, hw, rfl⟩

/-- Canonical surjective monoid homomorphism
`SpecialInverseMonoid W →* PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' W)`. -/
def toPresentedGroupHom (W : Set (FreeMonoid (α × Bool))) :
    SpecialInverseMonoid W →* PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' W) :=
  toGroup W (toPresentedGroupHom_rel W)

@[simp, grind =]
theorem toPresentedGroupHom_of (W : Set (FreeMonoid (α × Bool))) (a : α) :
    toPresentedGroupHom W (of W a) = PresentedGroup.of a :=
  toGroup_of W (toPresentedGroupHom_rel W) a

@[simp, grind =]
theorem toPresentedGroupHom_mkWord (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    toPresentedGroupHom W (mkWord W w) =
      PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' W)
        (PaperLib.FreeMonoid.toFreeGroup w) := by
  have hcomp :
      FreeGroup.lift (PresentedGroup.of (rels := PaperLib.FreeMonoid.toFreeGroup '' W)) =
        PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' W) :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  change toGroup W (toPresentedGroupHom_rel W) (mkWord W w) = _
  rw [toGroup_mkWord, hcomp, FreeMonoid.signedToFreeGroup_apply]

@[simp, grind =]
theorem toPresentedGroupHom_star (W : Set (FreeMonoid (α × Bool))) (x : SpecialInverseMonoid W) :
    toPresentedGroupHom W (star x) = (toPresentedGroupHom W x)⁻¹ :=
  toGroup_star W (toPresentedGroupHom_rel W) x

/-- Surjectivity of `SpecialInverseMonoid.toPresentedGroupHom W`. -/
theorem toPresentedGroupHom_surjective (W : Set (FreeMonoid (α × Bool))) :
    Function.Surjective (toPresentedGroupHom W) := fun g ↦ by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨w, rfl⟩ := PaperLib.FreeMonoid.toFreeGroup_surjective u
  exact ⟨mkWord W w, toPresentedGroupHom_mkWord W w⟩

private lemma freeGroup_lift_mkMaxGroupQuotient (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    FreeGroup.lift (fun a ↦ InverseSemigroup.mkMaxGroupQuotient (of W a))
      (PaperLib.FreeMonoid.toFreeGroup w) = InverseSemigroup.mkMaxGroupQuotient (mkWord W w) := by
  have hhom : (FreeGroup.lift (fun a ↦ InverseSemigroup.mkMaxGroupQuotient (of W a))).comp
        PaperLib.FreeMonoid.toFreeGroup =
      (MonoidHom.mk' (fun x ↦ InverseSemigroup.mkMaxGroupQuotient x)
        (fun x y ↦ map_mul InverseSemigroup.mkMaxGroupQuotient x y)).comp (mkWord W) := by
    ext ⟨a, b⟩; cases b
    · simp only [MonoidHom.comp_apply, PaperLib.FreeMonoid.toFreeGroup_of_false, map_inv,
        FreeGroup.lift_apply_of, mkWord_of_false, MonoidHom.mk'_apply,
        InverseSemigroup.mkMaxGroupQuotient_star]
    · simp only [MonoidHom.comp_apply, PaperLib.FreeMonoid.toFreeGroup_of_true,
        FreeGroup.lift_apply_of, mkWord_of_true, MonoidHom.mk'_apply]
  exact DFunLike.congr_fun hhom w

private lemma freeGroup_lift_mkMaxGroupQuotient_rels (W : Set (FreeMonoid (α × Bool))) :
    ∀ r ∈ PaperLib.FreeMonoid.toFreeGroup '' W,
      FreeGroup.lift (fun a ↦ InverseSemigroup.mkMaxGroupQuotient (of W a)) r = 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [freeGroup_lift_mkMaxGroupQuotient, mkWord_eq_one_of_mem W hw]
  exact mul_left_cancel (a := InverseSemigroup.mkMaxGroupQuotient (1 : SpecialInverseMonoid W))
    ((map_mul InverseSemigroup.mkMaxGroupQuotient (1 : SpecialInverseMonoid W) 1).symm.trans
      (by rw [mul_one, mul_one]))

/-- Canonical group isomorphism
`InverseSemigroup.MaxGroupQuotient (SpecialInverseMonoid W) ≃* PresentedGroup (toFreeGroup '' W)`.
-/
noncomputable def maxGroupQuotientMulEquiv (W : Set (FreeMonoid (α × Bool))) :
    InverseSemigroup.MaxGroupQuotient (SpecialInverseMonoid W) ≃*
      PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' W) :=
  MonoidHom.toMulEquiv
    (InverseSemigroup.MaxGroupQuotient.lift (toPresentedGroupHom W).toMulHom)
    (PresentedGroup.toGroup (freeGroup_lift_mkMaxGroupQuotient_rels W))
    (InverseSemigroup.MaxGroupQuotient.hom_ext fun x ↦ by
      obtain ⟨w, rfl⟩ := surjective_mkWord W x
      simp only [MonoidHom.comp_apply, InverseSemigroup.MaxGroupQuotient.lift_mk,
        MonoidHom.id_apply]
      change PresentedGroup.toGroup (freeGroup_lift_mkMaxGroupQuotient_rels W)
        (toPresentedGroupHom W (mkWord W w)) = _
      rw [toPresentedGroupHom_mkWord, PresentedGroup.toGroup_mk,
        freeGroup_lift_mkMaxGroupQuotient])
    (PresentedGroup.ext fun a ↦ by
      simp only [MonoidHom.comp_apply, PresentedGroup.toGroup.of,
        InverseSemigroup.MaxGroupQuotient.lift_mk, MonoidHom.id_apply]
      exact toPresentedGroupHom_of W a)

@[simp, grind =]
theorem maxGroupQuotientMulEquiv_mkWord (W : Set (FreeMonoid (α × Bool)))
    (w : FreeMonoid (α × Bool)) :
    maxGroupQuotientMulEquiv W (InverseSemigroup.mkMaxGroupQuotient (mkWord W w)) =
      PresentedGroup.mk (PaperLib.FreeMonoid.toFreeGroup '' W)
        (PaperLib.FreeMonoid.toFreeGroup w) :=
  toPresentedGroupHom_mkWord W w

/-- Compatibility of `SpecialInverseMonoid.toPresentedGroupHom W` with `maxGroupQuotientMulEquiv W`.
-/
theorem maxGroupQuotientMulEquiv_comp_mkMaxGroupQuotient (W : Set (FreeMonoid (α × Bool)))
    (x : SpecialInverseMonoid W) :
    maxGroupQuotientMulEquiv W (InverseSemigroup.mkMaxGroupQuotient x) =
      toPresentedGroupHom W x := by
  obtain ⟨w, rfl⟩ := surjective_mkWord W x
  rw [maxGroupQuotientMulEquiv_mkWord, toPresentedGroupHom_mkWord]

end PresentationAndMaxGroupQuotient

section UnitGeneration
variable {α : Type u}

/-- The set of images `mkWord W p` of all prefixes `p` of defining relators `r ∈ W` in
`SpecialInverseMonoid W`. -/
@[expose] def prefixImages (W : Set (FreeMonoid (α × Bool))) : Set (SpecialInverseMonoid W) :=
  {x | ∃ r ∈ W, ∃ p : FreeMonoid (α × Bool), p.toList <+: r.toList ∧ mkWord W p = x}

lemma prefixImages_def (W : Set (FreeMonoid (α × Bool))) :
    prefixImages W =
      {x | ∃ r ∈ W, ∃ p : FreeMonoid (α × Bool), p.toList <+: r.toList ∧ mkWord W p = x} := rfl

@[simp, grind =]
theorem mem_prefixImages_iff {W : Set (FreeMonoid (α × Bool))} {x : SpecialInverseMonoid W} :
    x ∈ prefixImages W ↔
      ∃ r ∈ W, ∃ p : FreeMonoid (α × Bool), p.toList <+: r.toList ∧ mkWord W p = x := Iff.rfl

/-- The set of units in `(SpecialInverseMonoid W)ˣ` whose underlying elements belong to
`SpecialInverseMonoid.prefixImages W`. -/
@[expose] def unitPrefixImages (W : Set (FreeMonoid (α × Bool))) : Set (SpecialInverseMonoid W)ˣ :=
  {u : (SpecialInverseMonoid W)ˣ | (u : SpecialInverseMonoid W) ∈ prefixImages W}

lemma unitPrefixImages_def (W : Set (FreeMonoid (α × Bool))) :
    unitPrefixImages W =
      {u : (SpecialInverseMonoid W)ˣ | (u : SpecialInverseMonoid W) ∈ prefixImages W} := rfl

@[simp, grind =]
theorem mem_unitPrefixImages_iff {W : Set (FreeMonoid (α × Bool))} {u : (SpecialInverseMonoid W)ˣ} :
    u ∈ unitPrefixImages W ↔ (u : SpecialInverseMonoid W) ∈ prefixImages W := Iff.rfl

/-- **Ivanov–Margolis–Meakin generation theorem for right units (`prefixImages` form)**: in any
special inverse monoid `SpecialInverseMonoid W`, `Monoid.rightUnitSubmonoid` equals
`Submonoid.closure (prefixImages W)`. -/
theorem rightUnitSubmonoid_eq_closure_prefixImages (W : Set (FreeMonoid (α × Bool))) :
    Monoid.rightUnitSubmonoid (SpecialInverseMonoid W) = Submonoid.closure (prefixImages W) := by
  rw [rightUnitSubmonoid_eq_closure_prefixes W]
  congr 1; ext x; simp only [mem_prefixImages_iff, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, ⟨w, hw, hp⟩, hpx⟩ ↦ ⟨w, hw, p, hp, hpx⟩,
    fun ⟨w, hw, p, hp, hpx⟩ ↦ ⟨p, ⟨w, hw, hp⟩, hpx⟩⟩

/-- **Ivanov–Margolis–Meakin generation theorem for units (monoid form)**: the group of units
`(SpecialInverseMonoid W)ˣ` is generated as a monoid by `unitPrefixImages W`. -/
theorem units_submonoid_eq_closure_unit_prefixes (W : Set (FreeMonoid (α × Bool))) :
    Submonoid.closure (unitPrefixImages W) = ⊤ := by
  rw [eq_top_iff]; intro u _
  have hu_mem : (u : SpecialInverseMonoid W) ∈ Submonoid.closure (prefixImages W) := by
    rw [← rightUnitSubmonoid_eq_closure_prefixImages W]
    exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨↑u⁻¹, Units.mul_inv u⟩
  have hind : ∀ x ∈ Submonoid.closure (prefixImages W), IsUnit x →
      x ∈ Submonoid.closure ((Units.val : (SpecialInverseMonoid W)ˣ → _) ''
        unitPrefixImages W) := fun x hx ↦ by
    induction hx using Submonoid.closure_induction with
    | mem _ hy => rintro ⟨v, rfl⟩; exact Submonoid.subset_closure ⟨v, hy, rfl⟩
    | one => exact fun _ ↦ Submonoid.one_mem _
    | mul x y hx hy ihx ihy =>
      intro hxyu
      obtain ⟨hxu, hyu⟩ := InverseMonoid.isUnit_left_and_right_of_mul_rightUnitSubmonoid
        ((rightUnitSubmonoid_eq_closure_prefixImages W).symm ▸ hx)
        ((rightUnitSubmonoid_eq_closure_prefixImages W).symm ▸ hy) hxyu
      exact Submonoid.mul_mem _ (ihx hxu) (ihy hyu)
  have hval := hind (u : SpecialInverseMonoid W) hu_mem u.isUnit
  have hmap : Submonoid.map (Units.coeHom (SpecialInverseMonoid W))
      (Submonoid.closure (unitPrefixImages W)) =
      Submonoid.closure ((Units.val : (SpecialInverseMonoid W)ˣ → _) '' unitPrefixImages W) :=
    MonoidHom.map_mclosure (Units.coeHom (SpecialInverseMonoid W)) (unitPrefixImages W)
  rw [← hmap, Submonoid.mem_map] at hval
  obtain ⟨v, hv, hvu⟩ := hval; rwa [← Units.ext hvu]

/-- **Ivanov–Margolis–Meakin subgroup generation**: `(SpecialInverseMonoid W)ˣ` is generated as a
group by `unitPrefixImages W`. -/
theorem units_eq_closure_unit_prefixes (W : Set (FreeMonoid (α × Bool))) :
    Subgroup.closure (unitPrefixImages W) = ⊤ := by
  rw [eq_top_iff]; intro u _
  have hu : u ∈ Submonoid.closure (unitPrefixImages W) := by
    rw [units_submonoid_eq_closure_unit_prefixes W]; exact Submonoid.mem_top u
  exact Submonoid.closure_le.mpr (fun _ hx ↦ Subgroup.subset_closure hx) hu

private lemma finite_prefixImages_of_finite {W : Set (FreeMonoid (α × Bool))} (hW : W.Finite) :
    (prefixImages W).Finite := by
  refine (hW.biUnion fun r _ ↦ (List.finite_toSet r.toList.inits).image
      (fun L ↦ mkWord W (FreeMonoid.ofList L))).subset fun x ⟨r, hr, p, hp, hpx⟩ ↦ ?_
  exact Set.mem_biUnion hr ⟨p.toList, (List.mem_inits p.toList r.toList).mpr hp,
    (congrArg (mkWord W) (FreeMonoid.ofList_toList p)).trans hpx⟩

/-- When the defining relator set `W` is finite,
`Monoid.rightUnitSubmonoid (SpecialInverseMonoid W)` is finitely generated (`Submonoid.FG`). -/
theorem fg_rightUnitSubmonoid_of_finite {W : Set (FreeMonoid (α × Bool))} (hW : W.Finite) :
    (Monoid.rightUnitSubmonoid (SpecialInverseMonoid W)).FG :=
  (Submonoid.fg_iff _).mpr
    ⟨prefixImages W, (rightUnitSubmonoid_eq_closure_prefixImages W).symm,
      finite_prefixImages_of_finite hW⟩

/-- When the defining relator set `W` is finite, the group of units `(SpecialInverseMonoid W)ˣ` is
finitely generated (`Group.FG`). -/
theorem fg_units_of_finite {W : Set (FreeMonoid (α × Bool))} (hW : W.Finite) :
    Group.FG (SpecialInverseMonoid W)ˣ :=
  Group.fg_iff.mpr ⟨unitPrefixImages W, units_eq_closure_unit_prefixes W,
    (finite_prefixImages_of_finite hW).preimage Units.val_injective.injOn⟩

end UnitGeneration

section EUnitaryAndCounterexamples

/-- If `M = SpecialInverseMonoid W` is $E$-unitary, then `toPresentedGroupHom W` is injective on
`Monoid.rightUnitSubmonoid M`. -/
theorem toPresentedGroupHom_injOn_rightUnitSubmonoid {α : Type u}
    {W : Set (FreeMonoid (α × Bool))} (hE : Semigroup.IsEUnitary (SpecialInverseMonoid W)) :
    Set.InjOn (toPresentedGroupHom W)
      (Monoid.rightUnitSubmonoid (SpecialInverseMonoid W) : Set (SpecialInverseMonoid W)) := by
  intro x hx y hy hxy
  apply InverseMonoid.mkMaxGroupQuotient_injOn_rightUnitSubmonoid hE hx hy
  apply (maxGroupQuotientMulEquiv W).injective
  rw [maxGroupQuotientMulEquiv_comp_mkMaxGroupQuotient,
    maxGroupQuotientMulEquiv_comp_mkMaxGroupQuotient, hxy]

/-- If `M = SpecialInverseMonoid W` is $E$-unitary, then `toPresentedGroupHom W` restricts to an
injective group homomorphism on `(SpecialInverseMonoid W)ˣ`. -/
theorem toPresentedGroupHom_units_injective {α : Type u}
    {W : Set (FreeMonoid (α × Bool))} (hE : Semigroup.IsEUnitary (SpecialInverseMonoid W)) :
    Function.Injective ((toPresentedGroupHom W).comp (Units.coeHom (SpecialInverseMonoid W))) := by
  intro u v huv
  exact Units.ext (toPresentedGroupHom_injOn_rightUnitSubmonoid hE
    (Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨(u⁻¹ : _ˣ), Units.mul_inv u⟩)
    (Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨(v⁻¹ : _ˣ), Units.mul_inv v⟩) huv)

private lemma mem_toPEquiv_one_partialPerm_iff {X : Type*} {x y : X} :
    y ∈ (1 : InverseSemigroup.PartialPerm X).toPEquiv x ↔ y = x := by
  rw [Pseudogroup.one_eq_sSup_idempotents,
    InverseSemigroup.PartialPerm.mem_sSup_iff_of_isCompatibleSet
      (InverseSemigroup.isCompatibleSet_idempotents (S := InverseSemigroup.PartialPerm X))]
  exact ⟨fun ⟨_, he, hye⟩ ↦ InverseSemigroup.PartialPerm.mem_idempotents_iff_eq.mp he x y hye,
    fun hyx ↦ ⟨InverseSemigroup.PartialPerm.partialId Set.univ,
      InverseSemigroup.PartialPerm.partialId_mem_idempotents Set.univ,
      InverseSemigroup.PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨Set.mem_univ x, hyx.symm⟩⟩⟩

private def doublePartialPerm : InverseSemigroup.PartialPerm ℕ :=
  ⟨{ toFun := fun n ↦ some (2 * n)
     invFun := fun m ↦ if m % 2 = 0 then some (m / 2) else none
     inv := fun n m ↦ by split_ifs <;> simp only [Option.some.injEq, false_iff] <;> omega }⟩

private def swap13PartialPerm : InverseSemigroup.PartialPerm ℕ :=
  ⟨(Equiv.swap (1 : ℕ) 3).toPEquiv⟩

/-- The unreduced one-relator special inverse monoid
$\mathrm{Inv}\langle a, b \mid a b a^{-1} = 1 \rangle$ (with `false` representing $a$ and `true`
representing $b$) is not $E$-unitary, witnessing the sharpness of cyclic reduction in the
Ivanov–Margolis–Meakin $E$-unitarity theorem. -/
theorem not_isEUnitary_abaInv :
    ¬ Semigroup.IsEUnitary
      (SpecialInverseMonoid
        ({FreeMonoid.of (false, true) * FreeMonoid.of (true, true) *
          FreeMonoid.of (false, false)} : Set (FreeMonoid (Bool × Bool)))) := by
  let Q : Set (FreeMonoid (Bool × Bool)) :=
    {FreeMonoid.of (false, true) * FreeMonoid.of (true, true) * FreeMonoid.of (false, false)}
  intro hE
  let aM : SpecialInverseMonoid Q := of Q false
  let bM : SpecialInverseMonoid Q := of Q true
  have hrel : aM * bM * star aM = 1 := by
    simpa only [map_mul, mkWord_of_true, mkWord_of_false] using
      mkWord_eq_one_of_mem Q (Set.mem_singleton _)
  have hes_idem : IsIdempotentElem ((star aM * aM) * bM) := by
    change ((star aM * aM) * bM) * ((star aM * aM) * bM) = (star aM * aM) * bM
    calc ((star aM * aM) * bM) * ((star aM * aM) * bM)
        = star aM * (aM * bM * star aM) * (aM * bM) := by simp only [mul_assoc]
      _ = (star aM * aM) * bM := by rw [hrel, mul_one, mul_assoc]
  have hb_idem : IsIdempotentElem bM :=
    hE (InverseSemigroup.star_mul_self_mem_idempotents aM) hes_idem
  let f : Bool → InverseSemigroup.PartialPerm ℕ :=
    fun c ↦ if c then swap13PartialPerm else doublePartialPerm
  have hf : ∀ r ∈ Q, FreeInverseMonoid.evalSignedWord f r = 1 := by
    rintro r rfl
    simp only [FreeInverseMonoid.evalSignedWord_mul, FreeInverseMonoid.evalSignedWord_of_true,
      FreeInverseMonoid.evalSignedWord_of_false, f, Bool.false_eq_true, ↓reduceIte]
    apply InverseSemigroup.PartialPerm.ext_mem_iff; intro x y
    rw [mem_toPEquiv_one_partialPerm_iff]
    simp only [InverseSemigroup.PartialPerm.toPEquiv_mul,
      InverseSemigroup.PartialPerm.toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem]
    constructor
    · rintro ⟨v, ⟨u, hu, hvu⟩, hyv⟩
      have hu' : u = 2 * x := (Option.some.inj hu).symm
      have hv' : v = Equiv.swap (1 : ℕ) 3 u := (Option.some.inj hvu).symm
      have hswap : Equiv.swap (1 : ℕ) 3 (2 * x) = 2 * x :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have hyv' : v = 2 * y := (Option.some.inj hyv).symm
      have h2eq : 2 * x = 2 * y := by rw [← hswap, ← hu', ← hv', hyv']
      omega
    · rintro rfl; refine ⟨2 * y, ⟨2 * y, rfl, ?_⟩, rfl⟩
      change some (Equiv.swap (1 : ℕ) 3 (2 * y)) = some (2 * y)
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  let φ : SpecialInverseMonoid Q →* InverseSemigroup.PartialPerm ℕ := lift Q (f := f) hf
  have hswap_idem : swap13PartialPerm ∈
      InverseSemigroup.idempotents (InverseSemigroup.PartialPerm ℕ) := by
    rw [InverseSemigroup.mem_idempotents_iff]
    have hmap : φ bM * φ bM = φ bM := by rw [← map_mul, hb_idem.eq]
    simpa only [φ, bM, lift_of, f, ↓reduceIte] using hmap
  have h13 : (3 : ℕ) ∈ swap13PartialPerm.toPEquiv 1 := by
    change some (Equiv.swap (1 : ℕ) 3 1) = some 3; rw [Equiv.swap_apply_left]
  exact absurd (InverseSemigroup.PartialPerm.mem_idempotents_iff_eq.mp hswap_idem 1 3 h13)
    (by decide)

private def mulThreePartialPerm : InverseSemigroup.PartialPerm ℕ :=
  ⟨{ toFun := fun n ↦ some (3 * n)
     invFun := fun m ↦ if m % 3 = 0 then some (m / 3) else none
     inv := fun n m ↦ by split_ifs <;> simp only [Option.some.injEq, false_iff] <;> omega }⟩

private def divThreeModOnePartialPerm : InverseSemigroup.PartialPerm ℕ :=
  ⟨{ toFun := fun m ↦ if m % 3 = 1 then some (m / 3) else none
     invFun := fun n ↦ some (3 * n + 1)
     inv := fun m n ↦ by split_ifs <;> simp only [Option.some.injEq, iff_false] <;> omega }⟩

private def xTwoRelatorPartialPerm : InverseSemigroup.PartialPerm ℕ :=
  ⟨{ toFun := fun m ↦ if m % 3 = 0 then some (m + 1) else if m = 2 then some 5 else none
     invFun := fun m ↦ if m % 3 = 1 then some (m - 1) else if m = 5 then some 2 else none
     inv := fun a b ↦ by
       split_ifs <;> simp only [Option.some.injEq, false_iff, iff_false] <;> omega }⟩

private def yTwoRelatorPartialPerm : InverseSemigroup.PartialPerm ℕ :=
  ⟨{ toFun := fun m ↦ if m % 3 = 1 then some (m - 1) else if m = 5 then some 5 else none
     invFun := fun m ↦ if m % 3 = 0 then some (m + 1) else if m = 5 then some 5 else none
     inv := fun a b ↦ by
       split_ifs <;> simp only [Option.some.injEq, false_iff, iff_false] <;> omega }⟩

private def twoRelatorMap : Fin 4 → InverseSemigroup.PartialPerm ℕ
  | ⟨0, _⟩ => mulThreePartialPerm
  | ⟨1, _⟩ => xTwoRelatorPartialPerm
  | ⟨2, _⟩ => divThreeModOnePartialPerm
  | ⟨3, _⟩ => yTwoRelatorPartialPerm

/-- The cyclically reduced two-relator special inverse monoid
$\mathrm{Inv}\langle a, x, c, y \mid a x c = 1,\; c^{-1} y a^{-1} = 1 \rangle$ (indexed on `Fin 4`
by `0 ↦ a, 1 ↦ x, 2 ↦ c, 3 ↦ y`) is not $E$-unitary, witnessing the sharpness of the single-relator
hypothesis in the Ivanov–Margolis–Meakin $E$-unitarity theorem. -/
theorem not_isEUnitary_twoRelator_cyclicallyReduced :
    ¬ Semigroup.IsEUnitary
      (SpecialInverseMonoid
        ({FreeMonoid.of ((0 : Fin 4), true) * FreeMonoid.of ((1 : Fin 4), true) *
            FreeMonoid.of ((2 : Fin 4), true),
          FreeMonoid.of ((2 : Fin 4), false) * FreeMonoid.of ((3 : Fin 4), true) *
            FreeMonoid.of ((0 : Fin 4), false)} : Set (FreeMonoid (Fin 4 × Bool)))) := by
  let Q : Set (FreeMonoid (Fin 4 × Bool)) :=
    {FreeMonoid.of ((0 : Fin 4), true) * FreeMonoid.of ((1 : Fin 4), true) *
      FreeMonoid.of ((2 : Fin 4), true),
     FreeMonoid.of ((2 : Fin 4), false) * FreeMonoid.of ((3 : Fin 4), true) *
      FreeMonoid.of ((0 : Fin 4), false)}
  intro hE
  let aM : SpecialInverseMonoid Q := of Q 0; let xM : SpecialInverseMonoid Q := of Q 1
  let cM : SpecialInverseMonoid Q := of Q 2; let yM : SpecialInverseMonoid Q := of Q 3
  have hrel1 : aM * xM * cM = 1 := by
    simpa only [map_mul, mkWord_of_true] using mkWord_eq_one_of_mem Q (Set.mem_insert _ _)
  have hrel2 : star cM * yM * star aM = 1 := by
    simpa only [map_mul, mkWord_of_true, mkWord_of_false] using
      mkWord_eq_one_of_mem Q (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hax_cancel : aM * xM * cM * star cM = aM * xM :=
    InverseMonoid.mul_mul_star_eq_of_mem_rightUnitSubmonoid
      (s := aM * xM) (x := cM) (by rw [hrel1]; exact Submonoid.one_mem _)
  have haxya : aM * (xM * yM) * star aM = 1 := by
    calc aM * (xM * yM) * star aM = (aM * xM) * yM * star aM := by simp only [mul_assoc]
      _ = (aM * xM * cM * star cM) * yM * star aM := by rw [hax_cancel]
      _ = (aM * xM * cM) * (star cM * yM * star aM) := by simp only [mul_assoc]
      _ = 1 := by rw [hrel1, hrel2, one_mul]
  have hes_idem : IsIdempotentElem ((star aM * aM) * (xM * yM)) := by
    change ((star aM * aM) * (xM * yM)) * ((star aM * aM) * (xM * yM)) = (star aM * aM) * (xM * yM)
    calc ((star aM * aM) * (xM * yM)) * ((star aM * aM) * (xM * yM))
        = star aM * (aM * (xM * yM) * star aM) * (aM * (xM * yM)) := by simp only [mul_assoc]
      _ = (star aM * aM) * (xM * yM) := by rw [haxya, mul_one, mul_assoc]
  have hxy_idem : IsIdempotentElem (xM * yM) :=
    hE (InverseSemigroup.star_mul_self_mem_idempotents aM) hes_idem
  have hf : ∀ r ∈ Q, FreeInverseMonoid.evalSignedWord twoRelatorMap r = 1 := by
    rintro r (rfl | rfl)
    · simp only [FreeInverseMonoid.evalSignedWord_mul, FreeInverseMonoid.evalSignedWord_of_true]
      apply InverseSemigroup.PartialPerm.ext_mem_iff; intro n m
      rw [mem_toPEquiv_one_partialPerm_iff]
      simp only [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
      constructor
      · rintro ⟨v, ⟨u, hu, hvu⟩, hmv⟩
        have hu' : u = 3 * n := (Option.some.inj hu).symm
        have hu0 : u % 3 = 0 := by omega
        have hv' : v = u + 1 := by
          change (if u % 3 = 0 then some (u + 1) else if u = 2 then some 5 else none) =
            some v at hvu
          simp only [hu0, ↓reduceIte, Option.some.injEq] at hvu; exact hvu.symm
        have hv1 : v % 3 = 1 := by omega
        change (if v % 3 = 1 then some (v / 3) else none) = some m at hmv
        simp only [hv1, ↓reduceIte, Option.some.injEq] at hmv; omega
      · rintro rfl; refine ⟨3 * m + 1, ⟨3 * m, rfl, ?_⟩, ?_⟩
        · change (if (3 * m) % 3 = 0 then some (3 * m + 1) else
              if 3 * m = 2 then some 5 else none) = some (3 * m + 1)
          have h0 : (3 * m) % 3 = 0 := by omega
          simp only [h0, ↓reduceIte]
        · change (if (3 * m + 1) % 3 = 1 then some ((3 * m + 1) / 3) else none) = some m
          have h1 : (3 * m + 1) % 3 = 1 := by omega
          simp only [h1, ↓reduceIte, Option.some.injEq]; omega
    · simp only [FreeInverseMonoid.evalSignedWord_mul, FreeInverseMonoid.evalSignedWord_of_true,
        FreeInverseMonoid.evalSignedWord_of_false]
      apply InverseSemigroup.PartialPerm.ext_mem_iff; intro n m
      rw [mem_toPEquiv_one_partialPerm_iff]
      simp only [InverseSemigroup.PartialPerm.toPEquiv_mul,
        InverseSemigroup.PartialPerm.toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem]
      constructor
      · rintro ⟨v, ⟨u, hu, hvu⟩, hmv⟩
        have hu' : u = 3 * n + 1 := by
          change (if u % 3 = 1 then some (u / 3) else none) = some n at hu
          by_cases h1 : u % 3 = 1
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hu; omega
          · simp only [h1, ↓reduceIte, reduceCtorEq] at hu
        have hu1 : u % 3 = 1 := by omega
        have hv' : v = u - 1 := by
          change (if u % 3 = 1 then some (u - 1) else if u = 5 then some 5 else none) =
            some v at hvu
          simp only [hu1, ↓reduceIte, Option.some.injEq] at hvu; exact hvu.symm
        have hmv' : v = 3 * m := (Option.some.inj hmv).symm; omega
      · rintro rfl; refine ⟨3 * m, ⟨3 * m + 1, ?_, ?_⟩, rfl⟩
        · change (if (3 * m + 1) % 3 = 1 then some ((3 * m + 1) / 3) else none) = some m
          have h1 : (3 * m + 1) % 3 = 1 := by omega
          simp only [h1, ↓reduceIte, Option.some.injEq]; omega
        · change (if (3 * m + 1) % 3 = 1 then some (3 * m + 1 - 1) else
              if 3 * m + 1 = 5 then some 5 else none) = some (3 * m)
          have h1 : (3 * m + 1) % 3 = 1 := by omega
          simp only [h1, ↓reduceIte, Option.some.injEq]; omega
  let φ : SpecialInverseMonoid Q →* InverseSemigroup.PartialPerm ℕ := lift Q (f := twoRelatorMap) hf
  have hxy_pp_idem : xTwoRelatorPartialPerm * yTwoRelatorPartialPerm ∈
      InverseSemigroup.idempotents (InverseSemigroup.PartialPerm ℕ) := by
    rw [InverseSemigroup.mem_idempotents_iff]
    have hmap : φ (xM * yM) * φ (xM * yM) = φ (xM * yM) := by rw [← map_mul, hxy_idem.eq]
    simpa only [φ, xM, yM, map_mul, lift_of, twoRelatorMap] using hmap
  have h25 : (5 : ℕ) ∈ (xTwoRelatorPartialPerm * yTwoRelatorPartialPerm).toPEquiv 2 := by
    rw [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.mem_trans]; refine ⟨5, ?_, ?_⟩
    · change (if (2 : ℕ) % 3 = 0 then some (2 + 1) else if (2 : ℕ) = 2 then some 5 else none) =
        some 5; decide
    · change (if (5 : ℕ) % 3 = 1 then some (5 - 1) else if (5 : ℕ) = 5 then some 5 else none) =
        some 5; decide
  exact absurd (InverseSemigroup.PartialPerm.mem_idempotents_iff_eq.mp hxy_pp_idem 2 5 h25)
    (by decide)

end EUnitaryAndCounterexamples

end SpecialInverseMonoid

end
