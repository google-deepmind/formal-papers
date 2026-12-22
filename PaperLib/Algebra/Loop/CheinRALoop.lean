module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.CheinLoop
public import PaperLib.Algebra.Loop.InnerMapping
public import PaperLib.Algebra.Loop.RingAlternative

import PaperLib.Algebra.Loop.HalfHom
import PaperLib.Algebra.Loop.MoufangAssociativity
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic.Ring

/-!
# Jespers–Leal–Milies Structure Theorem for Nonassociative RA-Loops

Classification of arbitrary nonassociative ring-alternative (RA) loops as Chein loops
`Loop.CheinLoop G hV4 g₀` over groups with Klein-four central quotient (`[JesLeaMil95]`):

- In any nonassociative RA-loop `L`, the nucleus coincides with the center
  (`IsRALoop.nucleus_eq_center`), and every square `x * x` lies in `center L`
  (`IsRALoop.sq_mem_center`).
- Any nonassociative RA-loop `L` contains an index-`2` associative normal subloop `G₀ ⊆ L`
  with `Z(G₀) = Z(L)` and `G₀ / Z(G₀) ≅ (ℤ/2ℤ)²` such that `L ≃* CheinLoop G₀ hV4 g₀` for
  some `g₀ ∈ Z(G₀)` (`IsRALoop.exists_subloop_cheinLoop_mulEquiv`,
  `IsRALoop.exists_cheinLoop_mulEquiv`).
- Consequently, the central quotient `L / Z(L)` has order `8`
  (`IsRALoop.card_quotient_center_eq_eight`), and every finite nonassociative RA-loop satisfies
  `|L| = 8 |Z(L)|` (`IsRALoop.card_eq_eight_mul_card_center`).

## Main declarations

- `Loop.IsRALoop.nucleus_eq_center`: coincidence of nucleus and center in nonassociative RA-loops.
- `Loop.IsRALoop.sq_mem_center`: centrality of squares in nonassociative RA-loops.
- `Loop.IsRALoop.exists_subloop_cheinLoop_mulEquiv`, `Loop.IsRALoop.exists_cheinLoop_mulEquiv`:
  realization of every nonassociative RA-loop as a Chein loop `CheinLoop G hV4 g₀`.
- `Loop.IsRALoop.card_quotient_center_eq_eight`, `Loop.IsRALoop.card_eq_eight_mul_card_center`:
  index-`8` law for the center of a nonassociative RA-loop.
- `Loop.OctonionUnitLoop.structure_witness`: concrete `16`-element witness verifying all
  structural properties on `OctonionUnitLoop`.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Loop

open scoped commutatorElement

section StructureTheorem

@[instance_reducible]
private def centerCommGroup (L : Type u) [Loop L] : CommGroup (center L) where
  mul a b := ⟨a.val * b.val, isSubloop_center.mul_mem a.property b.property⟩
  one := ⟨1, isSubloop_center.one_mem⟩
  inv a := ⟨leftInv a.val, by
    simpa only [leftInv_def] using isSubloop_center.rdiv_mem isSubloop_center.one_mem a.property⟩
  mul_assoc a b c := Subtype.ext ((mem_nucleus_iff.mp a.property.1).1 b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := Subtype.ext (leftInv_mul a.val)
  mul_comm a b := Subtype.ext (a.property.2 b.val)

variable {L : Type u} [Loop L]

private def loopComm (x y : L) : L := Quasigroup.ldiv (y * x) (x * y)

private def loopAssoc (x y z : L) : L := Quasigroup.ldiv (x * (y * z)) ((x * y) * z)

private theorem mul_loopComm (x y : L) : (y * x) * loopComm x y = x * y :=
  Quasigroup.mul_ldiv_cancel (y * x) (x * y)

private theorem mul_loopAssoc (x y z : L) : (x * (y * z)) * loopAssoc x y z = (x * y) * z :=
  Quasigroup.mul_ldiv_cancel (x * (y * z)) ((x * y) * z)

private theorem loopComm_eq_one_iff {x y : L} : loopComm x y = 1 ↔ x * y = y * x := by
  rw [loopComm, Quasigroup.ldiv_eq_iff, mul_one, eq_comm]

private theorem loopAssoc_eq_one_iff {x y z : L} :
    loopAssoc x y z = 1 ↔ Associates x y z := by
  rw [loopAssoc, Quasigroup.ldiv_eq_iff, mul_one, associates_iff, eq_comm]

private theorem center_assoc_left {c : L} (hc : c ∈ center L) (x y : L) :
    (c * x) * y = c * (x * y) := (mem_nucleus_iff.mp hc.1).1 x y

private theorem center_assoc_mid {c : L} (hc : c ∈ center L) (x y : L) :
    (x * c) * y = x * (c * y) := (mem_nucleus_iff.mp hc.1).2.1 x y

private theorem center_assoc_right {c : L} (hc : c ∈ center L) (x y : L) :
    (x * y) * c = x * (y * c) := (mem_nucleus_iff.mp hc.1).2.2 x y

/-- In any nonassociative RA-loop `L`, the nucleus equals the center: `nucleus L = center L`. -/
theorem IsRALoop.nucleus_eq_center (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) :
    nucleus L = center L := by
  have hM := hRA.isMoufang
  apply le_antisymm
  · intro n hn; refine ⟨hn, ?_⟩
    have mul_comm_not_nuc : ∀ b : L, b ∉ nucleus L → n * b = b * n := fun b hb ↦ by
      rw [← hM.midNucleus_eq_nucleus, mem_midNucleus_iff] at hb; push Not at hb
      obtain ⟨a, c, habc⟩ := hb
      have h1 : ¬ Associates a b c := by rwa [associates_iff]
      have hn1 := mem_nucleus_iff.mp hn
      have h2 : ¬ Associates (n * a) b c := by
        rw [associates_iff, hn1.1 a b, hn1.1 (a * b) c, hn1.1 a (b * c)]
        exact fun heq ↦ h1 (Quasigroup.mul_left_cancel heq)
      exact Quasigroup.mul_right_cancel (x := a * c) (calc
        (n * b) * (a * c) = n * (b * (a * c)) := hn1.1 b (a * c)
        _ = n * ((a * b) * c) := by rw [← (hRA.mul_eq_of_not_associates h1).2]
        _ = ((n * a) * b) * c := by rw [← hn1.1 (a * b) c, ← hn1.1 a b]
        _ = b * ((n * a) * c) := (hRA.mul_eq_of_not_associates h2).2
        _ = b * (n * (a * c)) := by rw [hn1.1 a c]
        _ = (b * n) * (a * c) := (hn1.2.1 b (a * c)).symm)
    intro x
    by_cases hx : x ∈ nucleus L
    · have hne : nucleus L ≠ Set.univ := fun h ↦ hna (nucleus_eq_univ_iff_mul_assoc.mp h)
      obtain ⟨y, hy⟩ : ∃ y : L, y ∉ nucleus L := by
        by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
      have hxy : x * y ∉ nucleus L := fun hmem ↦ by
        have hy' := isSubloop_nucleus.ldiv_mem hx hmem
        rw [Quasigroup.ldiv_mul_cancel] at hy'
        exact hy hy'
      have hn1 := mem_nucleus_iff.mp hn; have hx1 := mem_nucleus_iff.mp hx
      exact Quasigroup.mul_right_cancel (x := y) (calc
        (n * x) * y = n * (x * y) := hn1.1 x y
        _ = (x * y) * n := mul_comm_not_nuc (x * y) hxy
        _ = x * (y * n) := hx1.1 y n
        _ = x * (n * y) := by rw [mul_comm_not_nuc y hy]
        _ = (x * n) * y := (hx1.1 n y).symm)
    · exact mul_comm_not_nuc x hx
  · exact fun _ ha ↦ ha.1

private theorem associates_of_comm (hRA : IsRALoop L) {x y : L} (hcomm : x * y = y * x) (z : L) :
    Associates x y z := by
  by_contra h
  have h1 : ¬ Associates z x y := fun h' ↦ h (hRA.associates_perm h').2.2.1
  have hb := (hRA.mul_eq_of_not_associates h1).1
  rw [← hcomm] at hb; exact h1 ((associates_iff _ _ _).mpr hb)

/-- In any nonassociative RA-loop `L`, every square `x * x` lies in `center L`. -/
theorem IsRALoop.sq_mem_center (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (x : L) :
    x * x ∈ center L := by
  have hM := hRA.isMoufang
  rw [← hRA.nucleus_eq_center hna, ← hM.leftNucleus_eq_nucleus, mem_leftNucleus_iff]
  intro y z
  by_cases hxyz : Associates x y z
  · have haxyz : Associates x (x * y) z := by
      by_contra hnot
      have hnot' : ¬ Associates (x * y) x z := fun h ↦ hnot (hRA.associates_perm h).2.1
      have heq2 : (x * y) * z = y * (x * z) := Quasigroup.mul_left_cancel
        ((hRA.mul_eq_of_not_associates hnot').2.symm.trans (hM.moufang_left_outer x y z).symm)
      have hyxz := (associates_iff _ _ _).mp ((hRA.associates_perm hxyz).2.1)
      have hcomm := Quasigroup.mul_right_cancel (heq2.trans hyxz.symm)
      exact hnot (associates_of_comm hRA (by rw [hM.flexible x y, hcomm]) z)
    rw [hM.isLeftAlternative.left_alt, (associates_iff _ _ _).mp haxyz,
      (associates_iff _ _ _).mp hxyz, hM.isLeftAlternative.left_alt]
  · have hnot : ¬ Associates x (x * y) z := fun hok ↦ by
      have heq : (x * (x * y)) * z = ((x * y) * x) * z := by
        rw [(associates_iff _ _ _).mp hok, (hRA.mul_eq_of_not_associates hxyz).2,
          hM.moufang_left_outer x y z]
      have h1 := Quasigroup.mul_right_cancel heq
      rw [hM.flexible x y] at h1
      exact hxyz (associates_of_comm hRA (Quasigroup.mul_left_cancel h1) z)
    have hxz_not : ¬ Associates x z y := fun h ↦ hxyz (hRA.associates_perm h).1
    calc ((x * x) * y) * z = (x * (x * y)) * z := by rw [hM.isLeftAlternative.left_alt]
      _ = x * (z * (x * y)) := (hRA.mul_eq_of_not_associates hnot).1
      _ = x * ((x * z) * y) := by rw [(hRA.mul_eq_of_not_associates hxz_not).2]
      _ = (x * x) * (y * z) := by
          rw [(hRA.mul_eq_of_not_associates hxz_not).1, hM.isLeftAlternative.left_alt]

private theorem isMoufang_quotient_center (hRA : IsRALoop L) :
    IsMoufang (Loop.Quotient (center L) isNormalSubloop_center) := by
  rw [isMoufang_iff]
  refine Loop.Quotient.ind _ fun x ↦ Loop.Quotient.ind _ fun y ↦ Loop.Quotient.ind _ fun z ↦ ?_
  simp only [← map_mul]; rw [hRA.isMoufang.moufang_left_outer x y z]

private theorem loopComm_mem_center (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (x y : L) :
    loopComm x y ∈ center L := by
  have h2 : ∀ q : Loop.Quotient (center L) isNormalSubloop_center, q * q = 1 :=
    Loop.Quotient.ind _ fun a ↦ by
      rw [← map_mul, Loop.Quotient.mk'_eq_one_iff]; exact hRA.sq_mem_center hna a
  have hcomm := (isMoufang_quotient_center hRA).mul_comm_of_sq_eq_one h2
  rw [← Loop.Quotient.mk'_eq_one_iff (N := center L) isNormalSubloop_center, loopComm,
    map_ldiv, map_mul, map_mul, hcomm (Loop.Quotient.mk' _ y) (Loop.Quotient.mk' _ x),
    Loop.ldiv_self]

private theorem loopAssoc_mem_center (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (x y z : L) :
    loopAssoc x y z ∈ center L := by
  have h2 : ∀ q : Loop.Quotient (center L) isNormalSubloop_center, q * q = 1 :=
    Loop.Quotient.ind _ fun a ↦ by
      rw [← map_mul, Loop.Quotient.mk'_eq_one_iff]; exact hRA.sq_mem_center hna a
  have hassoc := (isMoufang_quotient_center hRA).mul_assoc_of_sq_eq_one h2
  rw [← Loop.Quotient.mk'_eq_one_iff (N := center L) isNormalSubloop_center, loopAssoc,
    map_ldiv, map_mul, map_mul, map_mul, map_mul,
    hassoc (Loop.Quotient.mk' _ x) (Loop.Quotient.mk' _ y) (Loop.Quotient.mk' _ z),
    Loop.ldiv_self]

private theorem loopComm_mul_self (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (u v : L) :
    loopComm u v * loopComm u v = 1 := by
  have hM := hRA.isMoufang
  have hcc := loopComm_mem_center hRA hna u v; have hu2 := hRA.sq_mem_center hna u
  have h1 : (u * u) * (v * u) = u * ((u * v) * u) := by
    rw [hM.isLeftAlternative.left_alt, hM.flexible u v]
  have hvu : u * v = (v * u) * loopComm u v := (mul_loopComm u v).symm
  have h2 : u * ((u * v) * u) = ((u * u) * (v * u)) * (loopComm u v * loopComm u v) := by
    calc u * ((u * v) * u) = u * (((v * u) * u) * loopComm u v) := by
          rw [hvu, center_assoc_mid hcc, hcc.2 u, ← center_assoc_right hcc]
      _ = (u * (v * (u * u))) * loopComm u v := by
          rw [← center_assoc_right hcc, hM.isRightAlternative.right_alt]
      _ = ((u * (u * u)) * v) * loopComm u v := by rw [← hu2.2 v, ← center_assoc_mid hu2]
      _ = ((u * u) * (u * v)) * loopComm u v := by rw [← hM.flexible u u, center_assoc_left hu2]
      _ = ((u * u) * (v * u)) * (loopComm u v * loopComm u v) := by
          rw [hvu, ← center_assoc_right hcc, center_assoc_right hcc]
  have h3 := h1.trans h2
  conv_lhs at h3 => rw [← mul_one ((u * u) * (v * u))]
  exact (Quasigroup.mul_left_cancel h3).symm

private theorem loopComm_symm (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (u v : L) :
    loopComm v u = loopComm u v := by
  have hc1 := loopComm_mem_center hRA hna u v; have hc2 := loopComm_mem_center hRA hna v u
  have h1 : (u * v) * (loopComm u v * loopComm v u) = (u * v) * 1 := by
    calc (u * v) * (loopComm u v * loopComm v u)
        = ((u * v) * loopComm v u) * loopComm u v := by
          rw [hc1.2 (loopComm v u), ← center_assoc_right hc1, center_assoc_right hc2]
      _ = (u * v) * 1 := by rw [mul_loopComm v u, mul_loopComm u v, mul_one]
  exact Quasigroup.mul_left_cancel
    ((Quasigroup.mul_left_cancel h1).trans (loopComm_mul_self hRA hna u v).symm)

private theorem loopAssoc_eq_loopComm_of_not_associates (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {u v w : L}
    (h : ¬ Associates u v w) :
    loopAssoc u v w = loopComm u v ∧ loopAssoc u v w = loopComm u w ∧
    loopAssoc u v w = loopComm v w ∧ loopAssoc u v w * loopAssoc u v w = 1 := by
  have h_uv_fn : ∀ a b c : L, ¬ Associates a b c → loopAssoc a b c = loopComm a b :=
    fun a b c habc ↦ by
      have hbac : ¬ Associates b a c := fun h' ↦ habc (hRA.associates_perm h').2.1
      have hc := loopComm_mem_center hRA hna a b
      exact Quasigroup.mul_left_cancel (x := a * (b * c)) (calc
        (a * (b * c)) * loopAssoc a b c = ((b * a) * loopComm a b) * c := by
          rw [mul_loopAssoc a b c, mul_loopComm a b]
        _ = (a * (b * c)) * loopComm a b := by
          rw [center_assoc_mid hc, hc.2 c, ← center_assoc_right hc,
            (hRA.mul_eq_of_not_associates hbac).2])
  have h_vw_fn : ∀ a b c : L, ¬ Associates a b c → loopAssoc a b c = loopComm b c :=
    fun a b c habc ↦ Quasigroup.mul_left_cancel (x := a * (b * c)) (calc
      (a * (b * c)) * loopAssoc a b c = a * (c * b) := by
        rw [mul_loopAssoc a b c, (hRA.mul_eq_of_not_associates habc).1]
      _ = (a * (b * c)) * loopComm b c := by
        have hcbc := loopComm_mem_center hRA hna b c
        rw [← mul_loopComm c b, loopComm_symm hRA hna b c, ← center_assoc_right hcbc])
  have huwv : ¬ Associates u w v := fun h' ↦ h (hRA.associates_perm h').1
  refine ⟨h_uv_fn u v w h, ?_, h_vw_fn u v w h, ?_⟩
  · calc loopAssoc u v w = loopComm v w := h_vw_fn u v w h
      _ = loopAssoc u w v := by rw [← loopComm_symm hRA hna v w, ← h_vw_fn u w v huwv]
      _ = loopComm u w := h_uv_fn u w v huwv
  · rw [h_uv_fn u v w h]; exact loopComm_mul_self hRA hna u v

private theorem loopAssoc_perm (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (u v w : L) :
    loopAssoc u w v = loopAssoc u v w ∧ loopAssoc v u w = loopAssoc u v w ∧
    loopAssoc v w u = loopAssoc u v w ∧ loopAssoc w u v = loopAssoc u v w ∧
    loopAssoc w v u = loopAssoc u v w := by
  by_cases h : Associates u v w
  · have hp := hRA.associates_perm h
    rw [← loopAssoc_eq_one_iff] at h
    rw [h, loopAssoc_eq_one_iff.mpr hp.1, loopAssoc_eq_one_iff.mpr hp.2.1,
      loopAssoc_eq_one_iff.mpr hp.2.2.1, loopAssoc_eq_one_iff.mpr hp.2.2.2.1,
      loopAssoc_eq_one_iff.mpr hp.2.2.2.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have e0 := loopAssoc_eq_loopComm_of_not_associates hRA hna h
    have e1 := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h' ↦ h (hRA.associates_perm h').1
    have e2 := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h' ↦ h (hRA.associates_perm h').2.1
    have e3 := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h' ↦ h (hRA.associates_perm h').2.2.2.1
    have e4 := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h' ↦ h (hRA.associates_perm h').2.2.1
    have e5 := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h' ↦ h (hRA.associates_perm h').2.2.2.2
    refine ⟨e1.1.trans e0.2.1.symm, ?_, ?_, ?_, ?_⟩
    · rw [e2.1, loopComm_symm hRA hna u v, e0.1]
    · rw [e3.2.1, loopComm_symm hRA hna u v, e0.1]
    · rw [e4.2.1, loopComm_symm hRA hna v w, e0.2.2.1]
    · rw [e5.2.2.1, loopComm_symm hRA hna u v, e0.1]

private theorem loopAssoc_mul_self (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (u v w : L) :
    loopAssoc u v w * loopAssoc u v w = 1 := by
  by_cases h : Associates u v w
  · rw [← loopAssoc_eq_one_iff] at h; rw [h, mul_one]
  · exact (loopAssoc_eq_loopComm_of_not_associates hRA hna h).2.2.2

private theorem loopComm_mul_right (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (x t₁ t₂ : L) :
    loopComm x (t₁ * t₂) = loopComm x t₁ * loopComm x t₂ * loopAssoc x t₁ t₂ := by
  have hc1 := loopComm_mem_center hRA hna x t₁; have hc2 := loopComm_mem_center hRA hna x t₂
  have ha1 := loopAssoc_mem_center hRA hna x t₁ t₂
  have ha3 := loopAssoc_mem_center hRA hna t₁ t₂ x
  have ha_eq1 : loopAssoc t₁ x t₂ = loopAssoc x t₁ t₂ := (loopAssoc_perm hRA hna x t₁ t₂).2.1
  have ha_eq2 : loopAssoc t₁ t₂ x = loopAssoc x t₁ t₂ := (loopAssoc_perm hRA hna x t₁ t₂).2.2.1
  have hsq : loopAssoc x t₁ t₂ * loopAssoc x t₁ t₂ = 1 := loopAssoc_mul_self hRA hna x t₁ t₂
  have step1 : x * (t₁ * t₂) = ((x * t₁) * t₂) * loopAssoc x t₁ t₂ := by
    rw [← mul_one (x * (t₁ * t₂)), ← hsq, ← center_assoc_right ha1, mul_loopAssoc]
  have step2 : (x * t₁) * t₂ = ((t₁ * x) * t₂) * loopComm x t₁ := by
    rw [← mul_loopComm x t₁, center_assoc_mid hc1, hc1.2 t₂, ← center_assoc_right hc1]
  have step3 : (t₁ * x) * t₂ = (t₁ * (x * t₂)) * loopAssoc x t₁ t₂ := by
    rw [← mul_loopAssoc t₁ x t₂, ha_eq1]
  have step4 : t₁ * (x * t₂) = (t₁ * (t₂ * x)) * loopComm x t₂ := by
    rw [← mul_loopComm x t₂, ← center_assoc_right hc2]
  have step5 : t₁ * (t₂ * x) = ((t₁ * t₂) * x) * loopAssoc x t₁ t₂ := by
    rw [← mul_one (t₁ * (t₂ * x)), ← hsq, ← ha_eq2, ← center_assoc_right ha3, mul_loopAssoc]
  let _ : CommGroup (center L) := centerCommGroup (L := L)
  let a : center L := ⟨loopAssoc x t₁ t₂, ha1⟩
  let b : center L := ⟨loopComm x t₁, hc1⟩; let c : center L := ⟨loopComm x t₂, hc2⟩
  have hr : ∀ (y : L) (u v : center L), (y * u.val) * v.val = y * (u * v).val :=
    fun y u v ↦ center_assoc_right v.property y u.val
  have hcm_eq : ((t₁ * t₂) * x) * loopComm x (t₁ * t₂) =
      ((t₁ * t₂) * x) * (b * c * a).val := calc
    ((t₁ * t₂) * x) * loopComm x (t₁ * t₂) = x * (t₁ * t₂) := mul_loopComm x (t₁ * t₂)
    _ = ((x * t₁) * t₂) * a.val := step1
    _ = ((t₁ * x) * t₂) * (b * a).val := by rw [step2]; exact hr _ b a
    _ = (t₁ * (x * t₂)) * (a * (b * a)).val := by rw [step3]; exact hr _ a (b * a)
    _ = (t₁ * (t₂ * x)) * (c * (a * (b * a))).val := by rw [step4]; exact hr _ c (a * (b * a))
    _ = ((t₁ * t₂) * x) * (a * (c * (a * (b * a)))).val := by
        rw [step5]; exact hr _ a (c * (a * (b * a)))
    _ = ((t₁ * t₂) * x) * (b * c * a).val := by
        have haa : a * a = 1 := Subtype.ext hsq
        have hce : a * (c * (a * (b * a))) = b * c * a := by
          calc a * (c * (a * (b * a))) = (a * a) * (b * c * a) := by ac_rfl
            _ = b * c * a := by rw [haa, one_mul]
        rw [hce]
  exact Quasigroup.mul_left_cancel hcm_eq

private theorem loopComm_center_right (x : L) {c : L} (hc : c ∈ center L) : loopComm x c = 1 :=
  loopComm_eq_one_iff.mpr (hc.2 x).symm

private theorem loopComm_mul_center_right (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {z : L} (hz : z ∈ center L) (x y : L) :
    loopComm x (y * z) = loopComm x y := by
  rw [loopComm_mul_right hRA hna x y z, loopComm_center_right x hz,
    loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr ((mem_nucleus_iff.mp hz.1).2.2 x y)),
    mul_one, mul_one]

private theorem pentagon_identity (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) (a b u x : L) :
    loopAssoc b u x * loopAssoc (a * b) u x * loopAssoc a (b * u) x *
      loopAssoc a b (u * x) * loopAssoc a b u = 1 := by
  have h1 := loopAssoc_mem_center hRA hna b u x; have h2 := loopAssoc_mem_center hRA hna (a * b) u x
  have h3 := loopAssoc_mem_center hRA hna a (b * u) x
  have h4 := loopAssoc_mem_center hRA hna a b (u * x); have h5 := loopAssoc_mem_center hRA hna a b u
  have w1 : ((a * b) * u) * x =
      (a * (b * (u * x))) * (loopAssoc a b (u * x) * loopAssoc (a * b) u x) := by
    rw [← mul_loopAssoc (a * b) u x, ← mul_loopAssoc a b (u * x), center_assoc_right h2]
  have w2 : ((a * b) * u) * x =
      (a * (b * (u * x))) * (loopAssoc b u x * loopAssoc a (b * u) x * loopAssoc a b u) := by
    calc ((a * b) * u) * x = ((a * (b * u)) * x) * loopAssoc a b u := by
          rw [← mul_loopAssoc a b u, center_assoc_mid h5, h5.2 x, ← center_assoc_right h5]
      _ = ((a * ((b * (u * x)) * loopAssoc b u x)) * loopAssoc a (b * u) x) * loopAssoc a b u := by
          rw [← mul_loopAssoc a (b * u) x, ← mul_loopAssoc b u x]
      _ = (a * (b * (u * x))) * (loopAssoc b u x * loopAssoc a (b * u) x * loopAssoc a b u) := by
          rw [← center_assoc_right h1 a (b * (u * x)), center_assoc_right h3 _ _,
            center_assoc_right h5 _ _]
  let _ : CommGroup (center L) := centerCommGroup (L := L)
  let c1 : center L := ⟨loopAssoc b u x, h1⟩; let c2 : center L := ⟨loopAssoc (a * b) u x, h2⟩
  let c3 : center L := ⟨loopAssoc a (b * u) x, h3⟩
  let c4 : center L := ⟨loopAssoc a b (u * x), h4⟩; let c5 : center L := ⟨loopAssoc a b u, h5⟩
  have heq' : c4 * c2 = c1 * c3 * c5 := Subtype.ext (Quasigroup.mul_left_cancel (w1.symm.trans w2))
  have h4sq : c4 * c4 = 1 := Subtype.ext (loopAssoc_mul_self hRA hna a b (u * x))
  have h2sq : c2 * c2 = 1 := Subtype.ext (loopAssoc_mul_self hRA hna (a * b) u x)
  exact congrArg Subtype.val (calc c1 * c2 * c3 * c4 * c5 = (c1 * c3 * c5) * (c4 * c2) := by ac_rfl
    _ = (c4 * c2) * (c4 * c2) := by rw [heq']
    _ = (c4 * c4) * (c2 * c2) := by ac_rfl
    _ = 1 := by rw [h4sq, h2sq, mul_one])

private theorem loopComm_eq_one_of_comm_two_not_associates (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b w p : L}
    (hw : ¬ Associates a b w) (hap : loopComm a p = 1) (hbp : loopComm b p = 1) :
    loopComm w p = 1 := by
  have h_wap : ∀ z : L, loopAssoc z a p = 1 := fun z ↦
    loopAssoc_eq_one_iff.mpr (hRA.associates_perm
      (associates_of_comm hRA (loopComm_eq_one_iff.mp hap) z)).2.2.2.1
  have h_byp : ∀ y : L, loopAssoc b y p = 1 := fun y ↦
    loopAssoc_eq_one_iff.mpr (hRA.associates_perm
      (associates_of_comm hRA (loopComm_eq_one_iff.mp hbp) y)).1
  have hp := pentagon_identity hRA hna b w a p
  rw [h_wap w, h_wap (b * w), h_byp (w * a), one_mul, one_mul, one_mul] at hp
  have hbwa_ne : loopAssoc b w a ≠ 1 := fun h1 ↦
    hw (hRA.associates_perm (loopAssoc_eq_one_iff.mp h1)).2.2.2.1
  have hbwa_eq : loopAssoc b w (a * p) = loopAssoc b w a := by
    have hmul := congrArg (· * loopAssoc b w a) hp
    rwa [one_mul, center_assoc_right (loopAssoc_mem_center hRA hna b w a),
      loopAssoc_mul_self hRA hna b w a, mul_one] at hmul
  have hbw_not : ¬ Associates b w a := by rw [← loopAssoc_eq_one_iff]; exact hbwa_ne
  have hbwap_not : ¬ Associates b w (a * p) := by
    rw [← loopAssoc_eq_one_iff, hbwa_eq]; exact hbwa_ne
  have hc1 := loopComm_mul_right hRA hna w a p
  rw [h_wap w, mul_one, ← (loopAssoc_eq_loopComm_of_not_associates hRA hna hbwap_not).2.2.1,
    hbwa_eq, ← (loopAssoc_eq_loopComm_of_not_associates hRA hna hbw_not).2.2.1] at hc1
  conv_lhs at hc1 => rw [← mul_one (loopAssoc b w a)]
  exact (Quasigroup.mul_left_cancel hc1).symm

private theorem mem_center_of_comm_two (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u p : L}
    (hnot : ¬ Associates a b u) (hap : loopComm a p = 1) (hbp : loopComm b p = 1) :
    p ∈ center L := by
  have hup := loopComm_eq_one_of_comm_two_not_associates hRA hna hnot hap hbp
  have mul_p : ∀ x y : L, loopComm x p = 1 → loopComm y p = 1 → loopComm (x * y) p = 1 :=
    fun x y hx hy ↦ by
      rw [loopComm_symm hRA hna, loopComm_mul_right hRA hna p x y, loopComm_symm hRA hna x p, hx,
        loopComm_symm hRA hna y p, hy, loopAssoc_eq_one_iff.mpr
          (hRA.associates_perm (associates_of_comm hRA (loopComm_eq_one_iff.mp hx) y)).2.1,
        mul_one, mul_one]
  have hab_p := mul_p a b hap hbp; have hbu_p := mul_p b u hbp hup
  have hcomm_all : ∀ x : L, p * x = x * p := fun x ↦ by
    rw [← loopComm_eq_one_iff, loopComm_symm hRA hna]
    have hp_id := pentagon_identity hRA hna a b u x
    by_cases h1 : Associates b u x
    · by_cases h2 : Associates (a * b) u x
      · by_cases h3 : Associates a (b * u) x
        · by_cases h4 : Associates a b (u * x)
          · rw [← loopAssoc_eq_one_iff] at h1 h2 h3 h4
            rw [h1, h2, h3, h4, one_mul, one_mul, one_mul, one_mul] at hp_id
            exact absurd (loopAssoc_eq_one_iff.mp hp_id) hnot
          · have huxp := loopComm_eq_one_of_comm_two_not_associates hRA hna h4 hap hbp
            rw [loopComm_symm hRA hna, loopComm_mul_right hRA hna p u x,
              loopComm_symm hRA hna u p, hup, one_mul, loopAssoc_eq_one_iff.mpr
                (hRA.associates_perm (associates_of_comm hRA
                  (loopComm_eq_one_iff.mp hup) x)).2.1, mul_one] at huxp
            rw [loopComm_symm hRA hna]; exact huxp
        · exact loopComm_eq_one_of_comm_two_not_associates hRA hna h3 hap hbu_p
      · exact loopComm_eq_one_of_comm_two_not_associates hRA hna h2 hab_p hup
    · exact loopComm_eq_one_of_comm_two_not_associates hRA hna h1 hbp hup
  rw [← hRA.nucleus_eq_center hna, ← hRA.isMoufang.leftNucleus_eq_nucleus]
  exact fun x y ↦ associates_of_comm hRA (hcomm_all x) y

private theorem loopComm_mem_pair (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) (x : L) :
    loopComm a x = 1 ∨ loopComm a x = loopAssoc a b u := by
  let s := loopAssoc a b u
  by_cases h1 : loopComm a x = 1; · exact Or.inl h1
  by_cases h2 : loopComm a x = s; · exact Or.inr h2
  exfalso
  have hab : loopComm a b = s := (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).1.symm
  have hau : loopComm a u = s := (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).2.1.symm
  have hbu : loopComm b u = s := (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).2.2.1.symm
  have hs_cen := loopAssoc_mem_center hRA hna a b u
  have hs_sq : s * s = 1 := loopAssoc_mul_self hRA hna a b u
  have habx : loopAssoc a b x = 1 := by_contra fun hne ↦ by
    have hax := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h ↦ hne (loopAssoc_eq_one_iff.mpr h)
    exact h2 (hax.2.1.symm.trans (hax.1.trans hab))
  have haux : loopAssoc a u x = 1 := by_contra fun hne ↦ by
    have hax := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h ↦ hne (loopAssoc_eq_one_iff.mpr h)
    exact h2 (hax.2.1.symm.trans (hax.1.trans hau))
  have habux : loopAssoc a b (u * x) = 1 := by_contra fun hne ↦ by
    have hax := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h ↦ hne (loopAssoc_eq_one_iff.mpr h)
    have hcm := loopComm_mul_right hRA hna a u x
    rw [← hax.2.1, hax.1, hab, hau, haux, mul_one] at hcm
    conv_lhs at hcm => rw [← mul_one s]
    exact h1 (Quasigroup.mul_left_cancel hcm).symm
  have habu_x : loopAssoc a (b * u) x = 1 := by_contra fun hne ↦ by
    have hax := loopAssoc_eq_loopComm_of_not_associates hRA hna
      fun h ↦ hne (loopAssoc_eq_one_iff.mpr h)
    have hcm := loopComm_mul_right hRA hna a b u
    rw [hab, hau] at hcm; change loopComm a (b * u) = s * s * s at hcm; rw [hs_sq, one_mul] at hcm
    exact h2 (hax.2.1.symm.trans (hax.1.trans hcm))
  have hp := pentagon_identity hRA hna a b u x
  rw [habux, habu_x, mul_one, mul_one] at hp
  have finish : ∀ {c : L}, ¬ Associates c u a →
      loopComm c (a * x) = 1 → loopComm u (a * x) = 1 → False := fun hnotc hc hu ↦ by
    have hax_cen := mem_center_of_comm_two hRA hna hnotc hc hu
    have haax_1 : loopComm a (a * x) = 1 := loopComm_eq_one_iff.mpr (hax_cen.2 a).symm
    rw [loopComm_mul_right hRA hna a a x, loopComm_eq_one_iff.mpr rfl, one_mul,
      loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr
        (hRA.isMoufang.isLeftAlternative.left_alt a x)), mul_one] at haax_1
    exact h1 haax_1
  by_cases hbx1 : loopAssoc b u x = 1
  · rw [hbx1, one_mul] at hp
    have habx' : loopAssoc (a * b) u x = s := by
      have hmul := congrArg (· * s) hp
      rwa [one_mul, center_assoc_right hs_cen, hs_sq, mul_one] at hmul
    have hn_abux : ¬ Associates (a * b) u x := fun h ↦
      hnot (loopAssoc_eq_one_iff.mp (habx'.symm.trans (loopAssoc_eq_one_iff.mpr h)))
    have hax_ab := loopAssoc_eq_loopComm_of_not_associates hRA hna hn_abux
    have hca : loopComm (a * b) a = s := by
      rw [loopComm_symm hRA hna, loopComm_mul_right hRA hna a a b, loopComm_eq_one_iff.mpr rfl,
        one_mul, loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr
          (hRA.isMoufang.isLeftAlternative.left_alt a b)), mul_one, hab]
    have hab_a_x : loopAssoc (a * b) a x = 1 := by_contra fun hne ↦ by
      have hax := loopAssoc_eq_loopComm_of_not_associates hRA hna
        fun h ↦ hne (loopAssoc_eq_one_iff.mpr h)
      rw [loopComm_symm hRA hna a (a * b)] at hax
      exact h2 (hax.2.2.1.symm.trans (hax.1.trans (by simpa [loopComm_symm hRA hna] using hca)))
    have habax_c : loopComm (a * b) (a * x) = 1 := by
      rw [loopComm_mul_right hRA hna (a * b) a x, hab_a_x, mul_one, hca, ← hax_ab.2.1, habx', hs_sq]
    have huax_c : loopComm u (a * x) = 1 := by
      rw [loopComm_mul_right hRA hna u a x, (loopAssoc_perm hRA hna a u x).2.1.trans haux,
        mul_one, loopComm_symm hRA hna, hau, ← hax_ab.2.2.1, habx', hs_sq]
    have habua_not : ¬ Associates (a * b) u a := fun hok ↦ by
      have hpb := pentagon_identity hRA hna a b u a
      have hbua_not : ¬ Associates b u a := fun h ↦ hnot (hRA.associates_perm h).2.2.2.1
      have h4_abua : loopAssoc a b (u * a) = s := Quasigroup.mul_left_cancel
        ((mul_loopAssoc a b (u * a)).trans (calc
          (a * b) * (u * a) = a * ((b * u) * a) := hRA.isMoufang.moufang_middle_right a b u
          _ = a * (b * (a * u)) := by rw [(hRA.mul_eq_of_not_associates hbua_not).1]
          _ = a * (b * ((u * a) * s)) := by rw [← mul_loopComm a u, hau]
          _ = (a * (b * (u * a))) * s := by
              rw [← center_assoc_right hs_cen b (u * a), ← center_assoc_right hs_cen a _]))
      rw [(loopAssoc_perm hRA hna a b u).2.2.1, loopAssoc_eq_one_iff.mpr hok,
        loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr (hRA.isMoufang.flexible a (b * u))),
        h4_abua] at hpb
      change s * 1 * 1 * s * s = 1 at hpb
      rw [mul_one, mul_one, hs_sq, one_mul] at hpb
      exact hnot (loopAssoc_eq_one_iff.mp hpb)
    exact finish habua_not habax_c huax_c
  · have hn_bux : ¬ Associates b u x := fun h ↦ hbx1 (loopAssoc_eq_one_iff.mpr h)
    have hax_bu := loopAssoc_eq_loopComm_of_not_associates hRA hna hn_bux
    have hbx : loopAssoc b u x = s := hax_bu.1.trans hbu
    have hbax_c : loopComm b (a * x) = 1 := by
      rw [loopComm_mul_right hRA hna b a x, (loopAssoc_perm hRA hna a b x).2.1.trans habx,
        mul_one, loopComm_symm hRA hna, hab, ← hax_bu.2.1, hbx, hs_sq]
    have huax_c : loopComm u (a * x) = 1 := by
      rw [loopComm_mul_right hRA hna u a x, (loopAssoc_perm hRA hna a u x).2.1.trans haux,
        mul_one, loopComm_symm hRA hna, hau, ← hax_bu.2.2.1, hbx, hs_sq]
    exact finish (fun h ↦ hnot (hRA.associates_perm h).2.2.2.1) hbax_c huax_c

private theorem associates_ab_mul (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) : Associates a b (a * b) := by
  have hM := hRA.isMoufang
  let s := loopAssoc a b u
  have hs_cen := loopAssoc_mem_center hRA hna a b u
  have hab_s : loopComm a b = s := (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).1.symm
  rw [associates_iff]
  calc (a * b) * (a * b) = (a * b) * ((b * a) * s) := by
        conv_lhs => rhs; rw [← mul_loopComm a b, hab_s]
    _ = ((a * b) * (b * a)) * s := (center_assoc_right hs_cen _ _).symm
    _ = (a * ((b * b) * a)) * s := by rw [hM.moufang_middle_right a b b]
    _ = (a * (a * (b * b))) * s := by rw [(hRA.sq_mem_center hna b).2 a]
    _ = a * (((a * b) * b) * s) := by
        rw [← center_assoc_right hs_cen a _, ← hM.isRightAlternative.right_alt a b]
    _ = a * (((a * b) * s) * b) := by
        rw [center_assoc_right hs_cen (a * b) b, ← hs_cen.2 b, ← center_assoc_mid hs_cen (a * b) b]
    _ = a * (b * (a * b)) := by
        rw [← hab_s, ← loopComm_symm hRA hna a b, mul_loopComm b a, hM.flexible b a]

private theorem associates_mul_center_right {z : L} (hz : z ∈ center L) (p q r : L) :
    Associates p q (z * r) ↔ Associates p q r := by
  rw [associates_iff, associates_iff]
  have hl : (p * q) * (z * r) = z * ((p * q) * r) := by
    rw [← center_assoc_mid hz, ← hz.2 (p * q), center_assoc_left hz]
  have hr : p * (q * (z * r)) = z * (p * (q * r)) := by
    rw [← center_assoc_mid hz q r, ← hz.2 q, center_assoc_left hz,
      ← center_assoc_mid hz p _, ← hz.2 p, center_assoc_left hz]
  rw [hl, hr]; exact ⟨fun h ↦ Quasigroup.mul_left_cancel h, fun h ↦ congrArg (z * ·) h⟩

private theorem mem_assocSub_iff (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) (x : L) :
    Associates a b x ↔
      ∃ z ∈ center L, ∃ g : L, (g = 1 ∨ g = a ∨ g = b ∨ g = a * b) ∧ x = z * g := by
  have hM := hRA.isMoufang
  let s := loopAssoc a b u
  have hs_cen := loopAssoc_mem_center hRA hna a b u
  have hs_sq : s * s = 1 := loopAssoc_mul_self hRA hna a b u
  have hab_s : loopComm a b = s := (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).1.symm
  constructor
  · intro hx
    have hcomm_a := loopComm_mem_pair hRA hna hnot x
    have hcomm_b : loopComm b x = 1 ∨ loopComm b x = s := by
      simpa only [s, (loopAssoc_perm hRA hna a b u).2.1] using
        loopComm_mem_pair hRA hna (fun h ↦ hnot (hRA.associates_perm h).2.1) x
    have mk_coset : ∀ g : L, g * g ∈ center L → loopComm a (g * x) = 1 →
        loopComm b (g * x) = 1 → ∃ z ∈ center L, x = z * g := fun g hg2 h1 h2 ↦ by
      have hzx := mem_center_of_comm_two hRA hna hnot h1 h2
      let c := Quasigroup.rdiv 1 (g * g)
      have hc := isSubloop_center.rdiv_mem isSubloop_center.one_mem hg2
      refine ⟨c * (g * x), isSubloop_center.mul_mem hc hzx, ?_⟩
      calc x = (c * (g * g)) * x := by rw [Quasigroup.rdiv_mul_cancel, one_mul]
        _ = c * (g * (g * x)) := by rw [center_assoc_left hc, hM.isLeftAlternative.left_alt]
        _ = (c * (g * x)) * g := by rw [← hzx.2 g, ← center_assoc_left hc]
    rcases hcomm_a with ha1 | ha2 <;> rcases hcomm_b with hb1 | hb2
    · exact ⟨x, mem_center_of_comm_two hRA hna hnot ha1 hb1, 1, Or.inl rfl, (mul_one x).symm⟩
    · have h1 : loopComm a (a * x) = 1 := by
        rw [loopComm_mul_right hRA hna a a x, loopComm_eq_one_iff.mpr rfl, one_mul,
          loopAssoc_eq_one_iff.mpr
            ((associates_iff _ _ _).mpr (hM.isLeftAlternative.left_alt a x)), mul_one, ha1]
      have h2 : loopComm b (a * x) = 1 := by
        rw [loopComm_mul_right hRA hna b a x, loopComm_symm hRA hna, hab_s, hb2,
          loopAssoc_eq_one_iff.mpr (hRA.associates_perm hx).2.1, mul_one, hs_sq]
      obtain ⟨z, hz, hxz⟩ := mk_coset a (hRA.sq_mem_center hna a) h1 h2
      exact ⟨z, hz, a, Or.inr (Or.inl rfl), hxz⟩
    · have h1 : loopComm a (b * x) = 1 := by
        rw [loopComm_mul_right hRA hna a b x, hab_s, ha2, loopAssoc_eq_one_iff.mpr hx, mul_one,
          hs_sq]
      have h2 : loopComm b (b * x) = 1 := by
        rw [loopComm_mul_right hRA hna b b x, loopComm_eq_one_iff.mpr rfl, one_mul,
          loopAssoc_eq_one_iff.mpr
            ((associates_iff _ _ _).mpr (hM.isLeftAlternative.left_alt b x)), mul_one, hb1]
      obtain ⟨z, hz, hxz⟩ := mk_coset b (hRA.sq_mem_center hna b) h1 h2
      exact ⟨z, hz, b, Or.inr (Or.inr (Or.inl rfl)), hxz⟩
    · have h_abx : loopAssoc a (a * b) x = 1 :=
        loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr (calc
          (a * (a * b)) * x = ((a * a) * b) * x := by rw [hM.isLeftAlternative.left_alt]
          _ = (a * a) * (b * x) := center_assoc_left (hRA.sq_mem_center hna a) b x
          _ = a * (a * (b * x)) := hM.isLeftAlternative.left_alt a (b * x)
          _ = a * ((a * b) * x) := by rw [← (associates_iff _ _ _).mp hx]))
      have h_bax : loopAssoc b (a * b) x = 1 :=
        loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr (calc
          (b * (a * b)) * x = (b * ((b * a) * s)) * x := by
            conv_lhs => lhs; rhs; rw [← mul_loopComm a b, hab_s]
          _ = ((b * (b * a)) * s) * x := by rw [← center_assoc_right hs_cen]
          _ = (((b * b) * a) * s) * x := by rw [← hM.isLeftAlternative.left_alt b a]
          _ = (((b * b) * a) * x) * s := by
            rw [center_assoc_mid hs_cen, hs_cen.2 x, ← center_assoc_right hs_cen]
          _ = ((b * b) * (a * x)) * s := by rw [center_assoc_left (hRA.sq_mem_center hna b)]
          _ = (b * (b * (a * x))) * s := by rw [hM.isLeftAlternative.left_alt]
          _ = b * (((b * a) * x) * s) := by
            rw [← (associates_iff _ _ _).mp (hRA.associates_perm hx).2.1,
              center_assoc_right hs_cen]
          _ = b * ((a * b) * x) := by
            rw [center_assoc_right hs_cen, ← hs_cen.2 x, ← center_assoc_mid hs_cen,
              ← mul_loopComm a b, hab_s]))
      have h1 : loopComm a ((a * b) * x) = 1 := by
        rw [loopComm_mul_right hRA hna a (a * b) x, h_abx, mul_one,
          loopComm_mul_right hRA hna a a b, loopComm_eq_one_iff.mpr rfl, one_mul,
          loopAssoc_eq_one_iff.mpr
            ((associates_iff _ _ _).mpr (hM.isLeftAlternative.left_alt a b)),
          mul_one, hab_s, ha2, hs_sq]
      have h2 : loopComm b ((a * b) * x) = 1 := by
        rw [loopComm_mul_right hRA hna b (a * b) x, h_bax, mul_one,
          loopComm_mul_right hRA hna b a b, loopComm_eq_one_iff.mpr rfl, mul_one,
          loopComm_symm hRA hna, hab_s,
          loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr (hM.flexible b a)),
          mul_one, hb2, hs_sq]
      obtain ⟨z, hz, hxz⟩ := mk_coset (a * b) (hRA.sq_mem_center hna (a * b)) h1 h2
      exact ⟨z, hz, a * b, Or.inr (Or.inr (Or.inr rfl)), hxz⟩
  · rintro ⟨z, hz, g, hg, rfl⟩
    rcases hg with hg | hg | hg | hg <;> rw [hg]
    · exact (associates_mul_center_right hz a b 1).mpr ((associates_iff _ _ _).mpr (by simp))
    · exact (associates_mul_center_right hz a b a).mpr
        ((associates_iff _ _ _).mpr (hM.flexible a b))
    · exact (associates_mul_center_right hz a b b).mpr
        ((associates_iff _ _ _).mpr (hM.isRightAlternative.right_alt a b))
    · exact (associates_mul_center_right hz a b (a * b)).mpr (associates_ab_mul hRA hna hnot)

private theorem assocSub_mul_mem (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) {x y : L} (hx : Associates a b x) (hy : Associates a b y) :
    Associates a b (x * y) := by
  have hM := hRA.isMoufang
  let s := loopAssoc a b u
  have hs_cen := loopAssoc_mem_center hRA hna a b u
  have hs_sq : s * s = 1 := loopAssoc_mul_self hRA hna a b u
  have hab_s : loopComm a b = s := (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).1.symm
  have hcen_sub : ∀ z ∈ center L, Associates a b z := fun z hz ↦
    (mem_assocSub_iff hRA hna hnot z).mpr ⟨z, hz, 1, Or.inl rfl, (mul_one z).symm⟩
  have hone : Associates a b (1 : L) := hcen_sub 1 isSubloop_center.one_mem
  have ha_mem : Associates a b a := (mem_assocSub_iff hRA hna hnot a).mpr
    ⟨1, isSubloop_center.one_mem, a, Or.inr (Or.inl rfl), (one_mul a).symm⟩
  have hb_mem : Associates a b b := (mem_assocSub_iff hRA hna hnot b).mpr
    ⟨1, isSubloop_center.one_mem, b, Or.inr (Or.inr (Or.inl rfl)), (one_mul b).symm⟩
  have hab_mem : Associates a b (a * b) := (mem_assocSub_iff hRA hna hnot (a * b)).mpr
    ⟨1, isSubloop_center.one_mem, a * b, Or.inr (Or.inr (Or.inr rfl)), (one_mul (a * b)).symm⟩
  obtain ⟨z₁, hz₁, g₁, hg₁, rfl⟩ := (mem_assocSub_iff hRA hna hnot x).mp hx
  obtain ⟨z₂, hz₂, g₂, hg₂, rfl⟩ := (mem_assocSub_iff hRA hna hnot y).mp hy
  have hpull : (z₁ * g₁) * (z₂ * g₂) = (z₁ * z₂) * (g₁ * g₂) := by
    rw [center_assoc_left hz₁, ← center_assoc_mid hz₂ g₁ g₂, ← hz₂.2 g₁,
      center_assoc_left hz₂, ← center_assoc_left hz₁]
  rw [hpull]
  refine (associates_mul_center_right (isSubloop_center.mul_mem hz₁ hz₂) a b (g₁ * g₂)).mpr ?_
  have ha2 := hRA.sq_mem_center hna a; have hb2 := hRA.sq_mem_center hna b
  have hba_eq : b * a = s * (a * b) := calc
    b * a = (b * a) * (s * s) := by rw [hs_sq, mul_one]
    _ = ((b * a) * s) * s := (center_assoc_right hs_cen _ _).symm
    _ = (a * b) * s := by rw [← hab_s, mul_loopComm a b]
    _ = s * (a * b) := (hs_cen.2 (a * b)).symm
  rcases hg₁ with hg1 | hg1 | hg1 | hg1 <;>
    rcases hg₂ with hg2 | hg2 | hg2 | hg2 <;> rw [hg1, hg2]
  · rw [mul_one]; exact hone
  · rw [one_mul]; exact ha_mem
  · rw [one_mul]; exact hb_mem
  · rw [one_mul]; exact hab_mem
  · rw [mul_one]; exact ha_mem
  · exact hcen_sub _ ha2
  · exact hab_mem
  · rw [← hM.isLeftAlternative.left_alt a b]
    exact (associates_mul_center_right ha2 a b b).mpr hb_mem
  · rw [mul_one]; exact hb_mem
  · rw [hba_eq]; exact (associates_mul_center_right hs_cen a b (a * b)).mpr hab_mem
  · exact hcen_sub _ hb2
  · have hm : b * (a * b) = (s * (b * b)) * a := calc
      b * (a * b) = (b * a) * b := (hM.flexible b a).symm
      _ = (s * (a * b)) * b := by rw [hba_eq]
      _ = s * (a * (b * b)) := by rw [center_assoc_left hs_cen, hM.isRightAlternative.right_alt]
      _ = (s * (b * b)) * a := by rw [← hb2.2 a, ← center_assoc_left hs_cen]
    rw [hm]
    exact (associates_mul_center_right (isSubloop_center.mul_mem hs_cen hb2) a b a).mpr ha_mem
  · rw [mul_one]; exact hab_mem
  · have hm : (a * b) * a = (s * (a * a)) * b := calc
      (a * b) * a = a * (s * (a * b)) := by rw [hM.flexible a b, hba_eq]
      _ = (s * (a * a)) * b := by
          rw [← center_assoc_mid hs_cen, ← hs_cen.2 a, center_assoc_left hs_cen,
            ← hM.isLeftAlternative.left_alt a b, center_assoc_left hs_cen]
    rw [hm]
    exact (associates_mul_center_right (isSubloop_center.mul_mem hs_cen ha2) a b b).mpr hb_mem
  · rw [hM.isRightAlternative.right_alt a b, ← hb2.2 a]
    exact (associates_mul_center_right hb2 a b a).mpr ha_mem
  · exact hcen_sub _ (hRA.sq_mem_center hna (a * b))

private theorem assocSub_mul_assoc (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) {x y z : L}
    (hx : Associates a b x) (hy : Associates a b y) (hz : Associates a b z) :
    (x * y) * z = x * (y * z) := by
  have hM := hRA.isMoufang
  obtain ⟨z₁, hz₁, g₁, hg₁, rfl⟩ := (mem_assocSub_iff hRA hna hnot x).mp hx
  obtain ⟨z₂, hz₂, g₂, hg₂, rfl⟩ := (mem_assocSub_iff hRA hna hnot y).mp hy
  obtain ⟨z₃, hz₃, g₃, hg₃, rfl⟩ := (mem_assocSub_iff hRA hna hnot z).mp hz
  have hass1 : ∀ {c : L}, c ∈ center L → ∀ p q r, Associates (c * p) q r ↔ Associates p q r :=
    fun hc p q r ↦ ⟨fun h ↦ (hRA.associates_perm
      ((associates_mul_center_right hc q r p).mp (hRA.associates_perm h).2.2.1)).2.2.2.1,
      fun h ↦ (hRA.associates_perm ((associates_mul_center_right hc q r p).mpr
        (hRA.associates_perm h).2.2.1)).2.2.2.1⟩
  have hass2 : ∀ {c : L}, c ∈ center L → ∀ p q r, Associates p (c * q) r ↔ Associates p q r :=
    fun hc p q r ↦ ⟨fun h ↦ (hRA.associates_perm
      ((associates_mul_center_right hc p r q).mp (hRA.associates_perm h).1)).1,
      fun h ↦ (hRA.associates_perm ((associates_mul_center_right hc p r q).mpr
        (hRA.associates_perm h).1)).1⟩
  rw [← associates_iff, hass1 hz₁, hass2 hz₂, associates_mul_center_right hz₃]
  have habab := associates_ab_mul hRA hna hnot
  have htwo : ∀ p q : L, Associates p p q ∧ Associates p q p ∧ Associates q p p := fun p q ↦
    ⟨(associates_iff _ _ _).mpr (hM.isLeftAlternative.left_alt p q),
     (associates_iff _ _ _).mpr (hM.flexible p q),
     (associates_iff _ _ _).mpr (hM.isRightAlternative.right_alt q p)⟩
  rcases hg₁ with hg1 | hg1 | hg1 | hg1 <;> rcases hg₂ with hg2 | hg2 | hg2 | hg2 <;>
    rcases hg₃ with hg3 | hg3 | hg3 | hg3 <;> rw [hg1, hg2, hg3] <;>
    first
    | exact (associates_iff _ _ _).mpr (by simp)
    | exact (htwo _ _).1 | exact (htwo _ _).2.1 | exact (htwo _ _).2.2
    | exact habab
    | exact (hRA.associates_perm habab).1 | exact (hRA.associates_perm habab).2.1
    | exact (hRA.associates_perm habab).2.2.1 | exact (hRA.associates_perm habab).2.2.2.1
    | exact (hRA.associates_perm habab).2.2.2.2

private theorem assocSub_isSubloop (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) : IsSubloop {x : L | Associates a b x} := by
  have hM := hRA.isMoufang; have hip := hM.hasInverseProperty; have h2s := hip.hasTwoSidedInverses
  have hcen_sub : ∀ z ∈ center L, Associates a b z := fun z hz ↦
    (mem_assocSub_iff hRA hna hnot z).mpr ⟨z, hz, 1, Or.inl rfl, (mul_one z).symm⟩
  have hinv : ∀ {x : L}, Associates a b x → Associates a b (leftInv x) := fun {x} hx ↦ by
    let c := Quasigroup.rdiv 1 (x * x)
    have hc := isSubloop_center.rdiv_mem isSubloop_center.one_mem (hRA.sq_mem_center hna x)
    have hli : leftInv x = c * x := leftInv_eq_iff.mpr (by
      rw [center_assoc_left hc, Quasigroup.rdiv_mul_cancel])
    rw [hli]; exact assocSub_mul_mem hRA hna hnot (hcen_sub _ hc) hx
  refine ⟨hcen_sub 1 isSubloop_center.one_mem, fun _ _ hx hy ↦ assocSub_mul_mem hRA hna hnot hx hy,
    fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
  · have hld : Quasigroup.ldiv x y = leftInv x * y := by
      have h1 := hip.1 x (Quasigroup.ldiv x y); rw [Quasigroup.mul_ldiv_cancel] at h1; exact h1.symm
    rw [hld]; exact assocSub_mul_mem hRA hna hnot (hinv hx) hy
  · have hrd : Quasigroup.rdiv x y = x * leftInv y := by
      have h1 := hip.2 y (Quasigroup.rdiv x y)
      rw [Quasigroup.rdiv_mul_cancel, ← h2s y] at h1; exact h1.symm
    rw [hrd]; exact assocSub_mul_mem hRA hna hnot hx (hinv hy)

private lemma assocTriple_props (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L} (hnot : ¬ Associates a b u) :
    loopAssoc a b u ∈ center L ∧ loopAssoc a b u ≠ 1 ∧
      loopAssoc a b u * loopAssoc a b u = 1 ∧
      loopComm a b = loopAssoc a b u ∧ loopComm a u = loopAssoc a b u ∧
      loopComm b u = loopAssoc a b u :=
  ⟨loopAssoc_mem_center hRA hna a b u,
   fun h1 ↦ hnot (loopAssoc_eq_one_iff.mp h1),
   loopAssoc_mul_self hRA hna a b u,
   (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).1.symm,
   (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).2.1.symm,
   (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot).2.2.1.symm⟩

private theorem not_mem_assocSub_coset_u (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u x : L}
    (hnot : ¬ Associates a b u) (hx : ¬ Associates a b x) :
    Associates a b (u * x) := by
  obtain ⟨hs_cen, hs_ne, hs_sq, hab_s, hau_s, hbu_s⟩ := assocTriple_props hRA hna hnot
  set s := loopAssoc a b u
  by_contra hux
  have h1 := loopAssoc_eq_loopComm_of_not_associates hRA hna hx
  have h2 := loopAssoc_eq_loopComm_of_not_associates hRA hna hux
  have hax : loopComm a x = s := h1.2.1.symm.trans (h1.1.trans hab_s)
  have hbx : loopComm b x = s := h1.2.2.1.symm.trans (h1.1.trans hab_s)
  have haux : loopComm a (u * x) = s := h2.2.1.symm.trans (h2.1.trans hab_s)
  have hbux : loopComm b (u * x) = s := h2.2.2.1.symm.trans (h2.1.trans hab_s)
  have h_bux : loopAssoc b u x = s := by
    have hcm := loopComm_mul_right hRA hna b u x
    rw [hbux, hbu_s, hbx, hs_sq, one_mul] at hcm; exact hcm.symm
  have hcomm_ab : ∀ y : L, ¬ Associates a b y → loopComm (a * b) y = s := fun y hy ↦ by
    have hy1 := loopAssoc_eq_loopComm_of_not_associates hRA hna hy
    have hy_a : loopComm y a = s := by
      rw [loopComm_symm hRA hna]; exact hy1.2.1.symm.trans (hy1.1.trans hab_s)
    have hy_b : loopComm y b = s := by
      rw [loopComm_symm hRA hna]; exact hy1.2.2.1.symm.trans (hy1.1.trans hab_s)
    have hny : ¬ Associates y a b := fun h ↦ hy (hRA.associates_perm h).2.2.1
    have hy_ab : loopAssoc y a b = s :=
      (loopAssoc_eq_loopComm_of_not_associates hRA hna hny).2.2.1.trans hab_s
    rw [loopComm_symm hRA hna, loopComm_mul_right hRA hna y a b, hy_a, hy_b, hy_ab,
      hs_sq, one_mul]
  have h_abux : loopAssoc (a * b) u x = s := by
    have hcm := loopComm_mul_right hRA hna (a * b) u x
    rw [hcomm_ab _ hux, hcomm_ab _ hnot, hcomm_ab _ hx, hs_sq, one_mul] at hcm; exact hcm.symm
  have h_abux' : loopAssoc a (b * u) x = s := by
    have h_abu : loopComm a (b * u) = s := by
      rw [loopComm_mul_right hRA hna a b u, hab_s, hau_s]
      change s * s * s = s; rw [hs_sq, one_mul]
    have h_abux_c : loopComm a ((b * u) * x) = s := by
      rw [← mul_loopAssoc b u x, h_bux, loopComm_mul_center_right hRA hna hs_cen,
        loopComm_mul_right hRA hna a b (u * x), hab_s, haux, h2.1, hab_s, hs_sq, one_mul]
    have hcm := loopComm_mul_right hRA hna a (b * u) x
    rw [h_abux_c, h_abu, hax, hs_sq, one_mul] at hcm; exact hcm.symm
  have hp := pentagon_identity hRA hna a b u x
  rw [h_bux, h_abux, h_abux', h2.1.trans hab_s] at hp
  change s * s * s * s * s = 1 at hp
  rw [hs_sq, one_mul, hs_sq, one_mul] at hp
  exact hs_ne hp

private theorem assocSub_quotient_kleinFour (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) (hG₀_subloop : IsSubloop {x : L | Associates a b x})
    (hG₀_assoc : ∀ {x y z : L}, Associates a b x → Associates a b y → Associates a b z →
      (x * y) * z = x * (y * z)) :
    let G₀ : Set L := {x : L | Associates a b x}
    let _ : Loop G₀ := hG₀_subloop.toLoop
    let _ : Group G₀ := hG₀_subloop.groupOfMulAssoc fun _ _ _ ↦ hG₀_assoc
    ∃ (hV4 : IsKleinFourCentralQuotient G₀),
      (∀ z : G₀, z ∈ Subgroup.center G₀ ↔ (z : L) ∈ center L) ∧
      (centralCommutator hV4).val = loopAssoc a b u ∧
      (∀ g : G₀, (g : L) ∈ center L → ((centralFlip hV4 g : G₀) : L) = g) ∧
      (∀ g : G₀, (g : L) ∉ center L →
        ((centralFlip hV4 g : G₀) : L) = (g : L) * loopAssoc a b u) := by
  intro G₀ _ _
  obtain ⟨hs_cen, hs_ne, hs_sq, hab_s, _⟩ := assocTriple_props hRA hna hnot
  set s := loopAssoc a b u
  have hM := hRA.isMoufang
  have ha_mem : a ∈ G₀ := (mem_assocSub_iff hRA hna hnot a).mpr
    ⟨1, isSubloop_center.one_mem, a, Or.inr (Or.inl rfl), (one_mul a).symm⟩
  have hb_mem : b ∈ G₀ := (mem_assocSub_iff hRA hna hnot b).mpr
    ⟨1, isSubloop_center.one_mem, b, Or.inr (Or.inr (Or.inl rfl)), (one_mul b).symm⟩
  have hab_mem : a * b ∈ G₀ := (mem_assocSub_iff hRA hna hnot (a * b)).mpr
    ⟨1, isSubloop_center.one_mem, a * b, Or.inr (Or.inr (Or.inr rfl)), (one_mul (a * b)).symm⟩
  have hcen_G₀ : ∀ z : G₀, z ∈ Subgroup.center G₀ ↔ (z : L) ∈ center L := fun z ↦ by
    refine ⟨fun hz ↦ ?_,
      fun hz ↦ Subgroup.mem_center_iff.mpr fun w ↦ Subtype.ext (hz.2 w.val).symm⟩
    have ha_z : loopComm a z.val = 1 :=
      loopComm_eq_one_iff.mpr (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨a, ha_mem⟩))
    have hb_z : loopComm b z.val = 1 :=
      loopComm_eq_one_iff.mpr (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨b, hb_mem⟩))
    exact mem_center_of_comm_two hRA hna hnot ha_z hb_z
  classical
  let toZ2 : L → ZMod 2 := fun l ↦ if l = 1 then 0 else 1
  have htoZ2_mul : ∀ l₁ l₂ : L, (l₁ = 1 ∨ l₁ = s) → (l₂ = 1 ∨ l₂ = s) →
      toZ2 (l₁ * l₂) = toZ2 l₁ + toZ2 l₂ := by
    rintro l₁ l₂ (rfl | rfl) (rfl | rfl)
    · simp only [mul_one, toZ2, ↓reduceIte, add_zero]
    · simp only [one_mul, toZ2, ↓reduceIte, hs_ne, zero_add]
    · simp only [mul_one, toZ2, ↓reduceIte, hs_ne, add_zero]
    · simp only [hs_sq, toZ2, ↓reduceIte, hs_ne]; decide
  have hcomm_b_pair : ∀ x : L, loopComm b x = 1 ∨ loopComm b x = s := fun x ↦ by
    simpa only [s, (loopAssoc_perm hRA hna a b u).2.1] using
      loopComm_mem_pair hRA hna (fun h ↦ hnot (hRA.associates_perm h).2.1) x
  let ψ : G₀ →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (toZ2 (loopComm b x.val), toZ2 (loopComm a x.val))
      map_one' := by
        change Multiplicative.ofAdd (toZ2 (loopComm b 1), toZ2 (loopComm a 1)) = 1
        rw [loopComm_center_right b isSubloop_center.one_mem,
          loopComm_center_right a isSubloop_center.one_mem]
        simp [toZ2]
      map_mul' := fun x y ↦ by
        have hba : loopAssoc b x.val y.val = 1 :=
          loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr
              (hG₀_assoc hb_mem x.property y.property))
        have haa : loopAssoc a x.val y.val = 1 :=
          loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr
              (hG₀_assoc ha_mem x.property y.property))
        change Multiplicative.ofAdd
            (toZ2 (loopComm b (x.val * y.val)), toZ2 (loopComm a (x.val * y.val))) =
          Multiplicative.ofAdd (toZ2 (loopComm b x.val), toZ2 (loopComm a x.val)) *
            Multiplicative.ofAdd (toZ2 (loopComm b y.val), toZ2 (loopComm a y.val))
        simp only [loopComm_mul_right hRA hna b x.val y.val,
          loopComm_mul_right hRA hna a x.val y.val, hba, haa, mul_one]
        congr 1; ext
        · exact htoZ2_mul _ _ (hcomm_b_pair x.val) (hcomm_b_pair y.val)
        · exact htoZ2_mul _ _ (loopComm_mem_pair hRA hna hnot x.val)
            (loopComm_mem_pair hRA hna hnot y.val) }
  have hψ_surj : Function.Surjective ψ := by
    intro p
    obtain ⟨⟨c₁, c₂⟩, hp⟩ : ∃ x : ZMod 2 × ZMod 2, p = Multiplicative.ofAdd x :=
      ⟨Multiplicative.toAdd p, rfl⟩
    subst hp
    have ha_s : loopComm b a = s := by rw [loopComm_symm hRA hna, hab_s]
    have hbb : loopComm b b = 1 := loopComm_eq_one_iff.mpr rfl
    have haa : loopComm a a = 1 := loopComm_eq_one_iff.mpr rfl
    have hab_b : loopComm b (a * b) = s := by
      rw [loopComm_mul_right hRA hna b a b, ha_s, hbb, mul_one,
        loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr (hM.flexible b a)), mul_one]
    have hab_a : loopComm a (a * b) = s := by
      rw [loopComm_mul_right hRA hna a a b, haa, one_mul, hab_s,
        loopAssoc_eq_one_iff.mpr ((associates_iff _ _ _).mpr (hM.isLeftAlternative.left_alt a b)),
        mul_one]
    fin_cases c₁ <;> fin_cases c₂
    · exact ⟨1, by
        change Multiplicative.ofAdd (toZ2 (loopComm b 1), toZ2 (loopComm a 1)) =
          Multiplicative.ofAdd (0, 0)
        simp [loopComm_center_right _ isSubloop_center.one_mem, toZ2]⟩
    · exact ⟨⟨b, hb_mem⟩, by simp [ψ, toZ2, hbb, hab_s, hs_ne]; rfl⟩
    · exact ⟨⟨a, ha_mem⟩, by simp [ψ, toZ2, ha_s, haa, hs_ne]; rfl⟩
    · exact ⟨⟨a * b, hab_mem⟩, by simp [ψ, toZ2, hab_b, hab_a, hs_ne]; rfl⟩
  have hψ_ker : ψ.ker = Subgroup.center G₀ := by
    ext x
    simp only [MonoidHom.mem_ker, hcen_G₀]
    change Multiplicative.ofAdd (toZ2 (loopComm b x.val), toZ2 (loopComm a x.val)) = 1 ↔
        x.val ∈ center L
    constructor
    · intro h
      have hp := congrArg Multiplicative.toAdd h
      have h1 : toZ2 (loopComm b x.val) = 0 := congrArg Prod.fst hp
      have h2 : toZ2 (loopComm a x.val) = 0 := congrArg Prod.snd hp
      dsimp only [toZ2] at h1 h2
      split_ifs at h1 with hb1; swap; · exact absurd h1 (by decide)
      split_ifs at h2 with ha1; swap; · exact absurd h2 (by decide)
      exact mem_center_of_comm_two hRA hna hnot ha1 hb1
    · intro hx
      rw [loopComm_center_right b hx, loopComm_center_right a hx]
      simp [toZ2]
  have hV4 : IsKleinFourCentralQuotient G₀ := (isKleinFourCentralQuotient_def G₀).mpr ⟨
    (QuotientGroup.congr (Subgroup.center G₀) ψ.ker (MulEquiv.refl G₀)
      (by ext x; simp [hψ_ker])).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)⟩
  have hs_G₀ : s ∈ G₀ := (mem_assocSub_iff hRA hna hnot s).mpr
    ⟨s, hs_cen, 1, Or.inl rfl, (mul_one s).symm⟩
  have hs_eq : centralCommutator hV4 = ⟨s, hs_G₀⟩ := by
    have hcomm_eq : ⁅(⟨a, ha_mem⟩ : G₀), (⟨b, hb_mem⟩ : G₀)⁆ = ⟨s, hs_G₀⟩ := by
      have h0 : (⁅(⟨a, ha_mem⟩ : G₀), (⟨b, hb_mem⟩ : G₀)⁆ * (⟨b, hb_mem⟩ * ⟨a, ha_mem⟩) : G₀) =
          ⟨a, ha_mem⟩ * ⟨b, hb_mem⟩ := by
        simp [commutatorElement_def, mul_assoc]
      have h1 : (⁅(⟨a, ha_mem⟩ : G₀), (⟨b, hb_mem⟩ : G₀)⁆ : G₀).val * (b * a) = s * (b * a) := by
        have h2 := congrArg Subtype.val h0
        change (⁅(⟨a, ha_mem⟩ : G₀), (⟨b, hb_mem⟩ : G₀)⁆ : G₀).val * (b * a) = a * b at h2
        rw [h2, ← mul_loopComm a b, hab_s, ← hs_cen.2 (b * a)]
      exact Subtype.ext (Quasigroup.mul_right_cancel h1)
    have hne : ⁅(⟨a, ha_mem⟩ : G₀), (⟨b, hb_mem⟩ : G₀)⁆ ≠ 1 := fun h1 ↦
      hs_ne (congrArg Subtype.val (hcomm_eq.symm.trans h1))
    exact (commutatorElement_eq_centralCommutator_of_ne_one hV4 hne).symm.trans hcomm_eq
  refine ⟨hV4, hcen_G₀, congrArg Subtype.val hs_eq, ?_, ?_⟩
  · intro g hg
    exact congrArg Subtype.val (centralFlip_of_mem_center hV4 ((hcen_G₀ g).mpr hg))
  · intro g hg
    have hg' : g ∉ Subgroup.center G₀ := fun h ↦ hg ((hcen_G₀ g).mp h)
    exact (congrArg Subtype.val (centralFlip_of_not_mem_center hV4 hg')).trans
      (by simp [hs_eq]; rfl)

private theorem chein_phi_properties (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) {a b u : L}
    (hnot : ¬ Associates a b u) (hG₀_subloop : IsSubloop {x : L | Associates a b x})
    (hG₀_assoc : ∀ {x y z : L}, Associates a b x → Associates a b y → Associates a b z →
      (x * y) * z = x * (y * z)) :
    let G₀ : Set L := {x : L | Associates a b x}
    let _ : Loop G₀ := hG₀_subloop.toLoop
    let _ : Group G₀ := hG₀_subloop.groupOfMulAssoc fun _ _ _ ↦ hG₀_assoc
    ∃ (hV4 : IsKleinFourCentralQuotient G₀) (g₀ : G₀),
      (∀ z : G₀, z ∈ Subgroup.center G₀ ↔ (z : L) ∈ center L) ∧
      g₀ ∈ Subgroup.center G₀ ∧
      Nonempty (L ≃* CheinLoop G₀ hV4 g₀) ∧
      ∃ φ : CheinLoop G₀ hV4 g₀ ≃* L, ∀ p : CheinLoop G₀ hV4 g₀,
        φ p = if p.snd then p.fst.val * u else p.fst.val := by
  intro G₀ hG₀_loop hG₀_group
  let _ : Loop G₀ := hG₀_loop
  let _ : Group G₀ := hG₀_group
  obtain ⟨hV4, hcen_G₀, hs_eq, hflip_mem, hflip_not_mem⟩ :=
    assocSub_quotient_kleinFour hRA hna hnot hG₀_subloop hG₀_assoc
  have hM := hRA.isMoufang; have hip := hM.hasInverseProperty
  obtain ⟨hs_cen, hs_ne, hs_sq, hab_s, hau_s, hbu_s⟩ := assocTriple_props hRA hna hnot
  set s := loopAssoc a b u
  have hcen_sub : center L ⊆ G₀ := fun z hz ↦
    (mem_assocSub_iff hRA hna hnot z).mpr ⟨z, hz, 1, Or.inl rfl, (mul_one z).symm⟩
  have hmul_coe : ∀ x y : G₀, ((x * y : G₀) : L) = (x : L) * (y : L) := fun _ _ ↦ rfl
  have hg_u_s : ∀ g : G₀, g.val ∉ center L → loopComm g.val u = s := fun g hg ↦ by
    obtain ⟨z, hz, k, hk, hgk⟩ := (mem_assocSub_iff hRA hna hnot g.val).mp g.property
    have hk_ne : k ≠ 1 := fun hk1 ↦ hg (by simpa [hgk, hk1] using hz)
    have hku : loopComm k u = s := by
      rcases hk with rfl | rfl | rfl | rfl
      · exact absurd rfl hk_ne
      · exact hau_s
      · exact hbu_s
      · rw [loopComm_symm hRA hna, loopComm_mul_right hRA hna u a b,
          ← loopComm_symm hRA hna u a, hau_s, ← loopComm_symm hRA hna u b, hbu_s,
          (loopAssoc_perm hRA hna a b u).2.2.2.1]
        change s * s * s = s; rw [hs_sq, one_mul]
    rw [hgk, loopComm_symm hRA hna, hz.2 k, loopComm_mul_center_right hRA hna hz,
      loopComm_symm hRA hna, hku]
  have hg_comm_u : ∀ g : G₀, g.val * u = u * (centralFlip hV4 g).val ∧
      u * g.val = (centralFlip hV4 g).val * u := fun g ↦ by
    by_cases hg : g.val ∈ center L
    · rw [hflip_mem g hg]; exact ⟨hg.2 u, (hg.2 u).symm⟩
    · rw [hflip_not_mem g hg]
      have hgu := hg_u_s g hg
      have h1 : g.val * u = u * (g.val * s) := by
        rw [← mul_loopComm g.val u, hgu, center_assoc_right hs_cen]
      have h2 : u * g.val = (g.val * s) * u := by
        rw [← mul_loopComm u g.val, loopComm_symm hRA hna, hgu,
          center_assoc_mid hs_cen, hs_cen.2 u, ← center_assoc_right hs_cen]
      exact ⟨h1, h2⟩
  have hg_u_not_G₀ : ∀ g : G₀, g.val * u ∉ G₀ := fun g hmem ↦ by
    have hu : u ∈ G₀ := by
      have := hG₀_subloop.ldiv_mem g.property hmem; rwa [Quasigroup.ldiv_mul_cancel] at this
    exact hnot hu
  have hnot_G₀_rep : ∀ x : L, x ∉ G₀ → ∃ g : G₀, x = g.val * u := fun x hx ↦ by
    let y : G₀ := ⟨u * x, not_mem_assocSub_coset_u hRA hna hnot hx⟩
    let c := Quasigroup.rdiv 1 (u * u)
    have hc : c ∈ center L :=
      isSubloop_center.rdiv_mem isSubloop_center.one_mem (hRA.sq_mem_center hna u)
    have hleft : leftInv u = c * u :=
      leftInv_eq_iff.mpr (by rw [center_assoc_left hc, Quasigroup.rdiv_mul_cancel])
    refine ⟨⟨c, hcen_sub hc⟩ * centralFlip hV4 y, ?_⟩
    calc x = leftInv u * (u * x) := (hip.1 u x).symm
      _ = (c * u) * y.val := by rw [hleft]
      _ = c * (u * y.val) := center_assoc_left hc u y.val
      _ = c * ((centralFlip hV4 y).val * u) := by rw [(hg_comm_u y).2]
      _ = (c * (centralFlip hV4 y).val) * u := (center_assoc_left hc _ u).symm
  let g₀ : G₀ := ⟨u * u, hcen_sub (hRA.sq_mem_center hna u)⟩
  have hg₀_cen : g₀ ∈ Subgroup.center G₀ := (hcen_G₀ g₀).mpr (hRA.sq_mem_center hna u)
  let φfun : CheinLoop G₀ hV4 g₀ → L := fun p ↦ if p.snd then p.fst.val * u else p.fst.val
  have hass_comm : ∀ g₁ g₂ : G₀, Associates g₁.val g₂.val u ↔ g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ associates_of_comm hRA (congrArg Subtype.val h) u⟩
    by_contra hne
    have hg1 : g₁.val ∉ center L := fun hz ↦ hne (Subtype.ext (hz.2 g₂.val))
    have hg2 : g₂.val ∉ center L := fun hz ↦ hne (Subtype.ext (hz.2 g₁.val).symm)
    have hg12 : (g₁ * g₂).val ∉ center L := fun hz ↦ hne (by
      have hc := Subgroup.mem_center_iff.mp ((hcen_G₀ (g₁ * g₂)).mpr hz) g₁
      rw [mul_assoc] at hc; exact mul_left_cancel hc)
    have hcm := loopComm_mul_right hRA hna u g₁.val g₂.val
    rw [← hmul_coe, loopComm_symm hRA hna (g₁ * g₂).val u, hg_u_s (g₁ * g₂) hg12,
      loopComm_symm hRA hna g₁.val u, hg_u_s g₁ hg1,
      loopComm_symm hRA hna g₂.val u, hg_u_s g₂ hg2, hs_sq, one_mul] at hcm
    exact hs_ne (hcm.trans (loopAssoc_eq_one_iff.mpr (hRA.associates_perm h).2.2.2.1))
  have hφ_mul : ∀ p q : CheinLoop G₀ hV4 g₀, φfun (p * q) = φfun p * φfun q := by
    have hass_mid : ∀ {z : L}, z ∈ center L → ∀ p q r : L,
        Associates p (q * z) r ↔ Associates p q r := fun hz p q r ↦ by
      rw [← hz.2 q]
      exact ⟨fun h ↦ (hRA.associates_perm ((associates_mul_center_right hz p r q).mp
        (hRA.associates_perm h).1)).1,
        fun h ↦ (hRA.associates_perm ((associates_mul_center_right hz p r q).mpr
          (hRA.associates_perm h).1)).1⟩
    rintro ⟨g₁, (_ | _)⟩ ⟨g₂, (_ | _)⟩ <;>
      simp only [φfun, CheinLoop.mul_false_false, CheinLoop.mul_false_true,
        CheinLoop.mul_true_false, CheinLoop.mul_true_true, Bool.false_eq_true, ↓reduceIte, hmul_coe]
    · by_cases hcom : g₁ * g₂ = g₂ * g₁
      · rw [← hmul_coe, ← hcom, hmul_coe, (associates_iff _ _ _).mp ((hass_comm g₁ g₂).mpr hcom)]
      · have hnot' : ¬ Associates g₂.val g₁.val u := fun h ↦ hcom ((hass_comm g₂ g₁).mp h).symm
        exact (hRA.mul_eq_of_not_associates hnot').2
    · by_cases hcom : g₁ * g₂ = g₂ * g₁
      · have hass_1u2 : Associates g₁.val u g₂.val :=
          (hRA.associates_perm ((hass_comm g₁ g₂).mpr hcom)).1
        have hflip_ass : Associates g₁.val (centralFlip hV4 g₂).val u := by
          by_cases hg2 : g₂.val ∈ center L
          · rw [hflip_mem g₂ hg2]; exact (hass_comm g₁ g₂).mpr hcom
          · rw [hflip_not_mem g₂ hg2]
            exact (hass_mid hs_cen _ _ _).mpr ((hass_comm g₁ g₂).mpr hcom)
        rw [(associates_iff _ _ _).mp hflip_ass, ← (hg_comm_u g₂).2,
          ((associates_iff _ _ _).mp hass_1u2).symm]
      · have hg2_nc : g₂.val ∉ center L := fun hz ↦ hcom (Subtype.ext (hz.2 g₁.val).symm)
        have hf2 : (centralFlip hV4 g₂).val = g₂.val * s := hflip_not_mem g₂ hg2_nc
        have hnot1 : ¬ Associates g₁.val g₂.val u := fun h ↦ hcom ((hass_comm g₁ g₂).mp h)
        have hnot2 : ¬ Associates g₁.val u g₂.val := fun h ↦ hnot1 (hRA.associates_perm h).1
        have hnot3 : ¬ Associates g₁.val (g₂.val * s) u := fun h ↦
          hnot1 ((hass_mid hs_cen g₁.val g₂.val u).mp h)
        have h_12 : loopComm g₁.val g₂.val = s := by
          have hne : ⁅g₁, g₂⁆ ≠ 1 := fun h1 ↦
            hcom (commutatorElement_eq_one_iff_mul_comm.mp h1)
          have hmul_eq : g₁.val * g₂.val = (g₂.val * g₁.val) * s := by
            rw [← hs_cen.2 (g₂.val * g₁.val)]
            simpa [hmul_coe, commutatorElement_def, mul_assoc, hs_eq] using
              congrArg (fun z : G₀ ↦ (z * (g₂ * g₁)).val)
                (commutatorElement_eq_centralCommutator_of_ne_one hV4 hne)
          exact Quasigroup.mul_left_cancel (x := g₂.val * g₁.val)
            ((mul_loopComm g₁.val g₂.val).trans hmul_eq)
        have hla1 : loopAssoc g₁.val u g₂.val = s :=
          (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot2).2.1.trans h_12
        have hla2 : loopAssoc g₁.val (g₂.val * s) u = s := by
          have heq := (loopAssoc_eq_loopComm_of_not_associates hRA hna hnot3).1
          rw [loopComm_mul_center_right hRA hna hs_cen] at heq
          exact heq.trans h_12
        calc (g₁.val * (centralFlip hV4 g₂).val) * u
            = (g₁.val * (g₂.val * s)) * u := by rw [hf2]
          _ = (g₁.val * ((g₂.val * s) * u)) * loopAssoc g₁.val (g₂.val * s) u :=
              (mul_loopAssoc g₁.val (g₂.val * s) u).symm
          _ = (g₁.val * ((g₂.val * s) * u)) * s := by rw [hla2]
          _ = (g₁.val * (u * g₂.val)) * loopAssoc g₁.val u g₂.val := by
              rw [← hf2, ← (hg_comm_u g₂).2, hla1]
          _ = (g₁.val * u) * g₂.val := mul_loopAssoc g₁.val u g₂.val
    · calc (g₀.val * (centralFlip hV4 g₂).val) * g₁.val
          = g₀.val * ((centralFlip hV4 g₂).val * g₁.val) :=
            (mem_nucleus_iff.mp (hRA.sq_mem_center hna u).1).1 _ _
        _ = (u * u) * (centralFlip hV4 (centralFlip hV4 g₁ * g₂)).val := by
            rw [centralFlip_mul, centralFlip_centralFlip, hmul_coe]
        _ = u * (u * (centralFlip hV4 (centralFlip hV4 g₁ * g₂)).val) :=
            hM.isLeftAlternative.left_alt u _
        _ = u * (((centralFlip hV4 g₁).val * g₂.val) * u) := by
            rw [← (hg_comm_u (centralFlip hV4 g₁ * g₂)).1, hmul_coe]
        _ = (u * (centralFlip hV4 g₁).val) * (g₂.val * u) :=
            (hM.moufang_middle_right u _ _).symm
        _ = (g₁.val * u) * (g₂.val * u) := by rw [← (hg_comm_u g₁).1]
  let φ : CheinLoop G₀ hV4 g₀ →* L :=
    { toFun := φfun
      map_one' := rfl
      map_mul' := hφ_mul }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨g₁, (_ | _)⟩ ⟨g₂, (_ | _)⟩ h
      · simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, φfun, Bool.false_eq_true, ↓reduceIte] at h
        exact congrArg (fun x : G₀ ↦ (⟨x, false⟩ : CheinLoop G₀ hV4 g₀)) (Subtype.ext h)
      · simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, φfun, Bool.false_eq_true, ↓reduceIte] at h
        exact absurd (h ▸ g₁.property) (hg_u_not_G₀ g₂)
      · simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, φfun, Bool.false_eq_true, ↓reduceIte] at h
        exact absurd (h.symm ▸ g₂.property) (hg_u_not_G₀ g₁)
      · simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, φfun, ↓reduceIte] at h
        exact congrArg (fun x : G₀ ↦ (⟨x, true⟩ : CheinLoop G₀ hV4 g₀))
          (Subtype.ext (Quasigroup.mul_right_cancel h))
    · intro x
      by_cases hx : x ∈ G₀
      · exact ⟨⟨⟨x, hx⟩, false⟩, rfl⟩
      · obtain ⟨g, rfl⟩ := hnot_G₀_rep x hx
        exact ⟨⟨g, true⟩, rfl⟩
  let φEquiv : CheinLoop G₀ hV4 g₀ ≃* L := MulEquiv.ofBijective φ hφ_bij
  exact ⟨hV4, g₀, hcen_G₀, hg₀_cen, ⟨φEquiv.symm⟩, φEquiv, fun _ ↦ rfl⟩

/-- Part (2) of the Jespers–Leal–Milies structure theorem: every nonassociative RA-loop `L`
contains an index-`2` associative normal subloop `G₀ ⊆ L` with `Z(G₀) = Z(L)` and
`G₀ / Z(G₀) ≅ (ℤ/2ℤ)²` such that `L ≃* CheinLoop G₀ hV4 g₀` for some `g₀ ∈ Z(G₀)`. -/
theorem IsRALoop.exists_subloop_cheinLoop_mulEquiv (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) :
    ∃ (G₀ : Set L) (_ : IsSubloop G₀) (hN : IsNormalSubloop G₀)
        (_ : Group G₀) (hV4 : IsKleinFourCentralQuotient G₀) (g₀ : G₀),
      (∀ x y : G₀, ((x * y : G₀) : L) = (x : L) * (y : L)) ∧
      ((1 : G₀) : L) = 1 ∧
      Nat.card (Loop.Quotient G₀ hN) = 2 ∧
      (∀ z : G₀, z ∈ Subgroup.center G₀ ↔ (z : L) ∈ center L) ∧
      g₀ ∈ Subgroup.center G₀ ∧
      Nonempty (L ≃* CheinLoop G₀ hV4 g₀) := by
  obtain ⟨a, b, u, hnot⟩ : ∃ a b u : L, ¬ Associates a b u := by
    push Not at hna; simpa only [associates_iff] using hna
  let G₀ : Set L := {x : L | Associates a b x}
  have hG₀_subloop : IsSubloop G₀ := assocSub_isSubloop hRA hna hnot
  have hG₀_assoc : ∀ {x y z : L}, x ∈ G₀ → y ∈ G₀ → z ∈ G₀ → (x * y) * z = x * (y * z) :=
    fun hx hy hz ↦ assocSub_mul_assoc hRA hna hnot hx hy hz
  let _ : Loop G₀ := hG₀_subloop.toLoop
  let hG₀_group : Group G₀ := hG₀_subloop.groupOfMulAssoc fun _ _ _ ↦ hG₀_assoc
  let _ : Group G₀ := hG₀_group
  obtain ⟨hV4, g₀, hcen_G₀, hg₀_cen, ⟨e⟩, φ, hφ_eq⟩ :=
    chein_phi_properties hRA hna hnot hG₀_subloop hG₀_assoc
  have hmul_coe : ∀ x y : G₀, ((x * y : G₀) : L) = (x : L) * (y : L) := fun _ _ ↦ rfl
  have hone_coe : ((1 : G₀) : L) = 1 := rfl
  let sndHom : CheinLoop G₀ hV4 g₀ →* Multiplicative (ZMod 2) :=
    { toFun := fun p ↦ Multiplicative.ofAdd (if p.snd then 1 else 0)
      map_one' := rfl
      map_mul' := fun p q ↦ by
        rcases p with ⟨g₁, (_ | _)⟩ <;> rcases q with ⟨g₂, (_ | _)⟩
        · rfl
        · rfl
        · rfl
        · exact (congrArg Multiplicative.ofAdd (by decide : (0 : ZMod 2) = 1 + 1)).trans
            (ofAdd_add (1 : ZMod 2) 1) }
  let e' : L ≃* CheinLoop G₀ hV4 g₀ := φ.symm
  let θ : L →* Multiplicative (ZMod 2) := sndHom.comp e'.toMonoidHom
  have hker_eq : {x : L | θ x = 1} = G₀ := by
    ext x
    change Multiplicative.ofAdd (if (e' x).snd then (1 : ZMod 2) else 0) = 1 ↔ x ∈ G₀
    constructor
    · intro h
      have hsnd : (e' x).snd = false := by
        by_contra hb
        have ht : (e' x).snd = true := Bool.eq_true_of_not_eq_false hb
        rw [ht] at h
        exact absurd (congrArg Multiplicative.toAdd h) (by decide)
      have hx_eq : x = φ (e' x) := (φ.apply_symm_apply x).symm
      have hfx : φ (e' x) = (e' x).fst.val := by
        rw [hφ_eq]; simp [hsnd]
      rw [hx_eq, hfx]; exact (e' x).fst.property
    · intro hx
      have he : e' x = ⟨⟨x, hx⟩, false⟩ := φ.injective (by
        rw [φ.apply_symm_apply x, hφ_eq]; rfl)
      rw [he]; rfl
  have hN : IsNormalSubloop G₀ := hker_eq ▸ isNormalSubloop_ker θ
  have hcard : Nat.card (Loop.Quotient G₀ hN) = 2 := by
    let hq_eq : Loop.Quotient G₀ hN ≃
        Loop.Quotient {x : L | θ x = 1} (isNormalSubloop_ker θ) :=
      { toFun := _root_.Quotient.lift (fun x ↦ Loop.Quotient.mk' _ x) fun x y hxy ↦
          (Loop.Quotient.mk'_eq_mk'_iff _).mpr (hker_eq.symm ▸ hxy)
        invFun := _root_.Quotient.lift (fun x ↦ Loop.Quotient.mk' _ x) fun x y hxy ↦
          (Loop.Quotient.mk'_eq_mk'_iff _).mpr (hker_eq ▸ hxy)
        left_inv := Loop.Quotient.ind _ fun _ ↦ rfl
        right_inv := Loop.Quotient.ind _ fun _ ↦ rfl }
    have hrange : Loop.rangeSubgroup θ = ⊤ := by
      rw [eq_top_iff]; intro z _
      obtain ⟨c, rfl⟩ : ∃ c : ZMod 2, Multiplicative.ofAdd c = z := ⟨Multiplicative.toAdd z, rfl⟩
      fin_cases c
      · exact ⟨1, map_one θ⟩
      · refine ⟨u, ?_⟩
        have heu : e' u = ⟨1, true⟩ := φ.injective (by
          rw [φ.apply_symm_apply u, hφ_eq]; simp [hone_coe])
        change sndHom (e' u) = Multiplicative.ofAdd 1
        rw [heu]; rfl
    rw [Nat.card_congr hq_eq, Nat.card_congr (Loop.Quotient.equivRangeGroup θ).toEquiv, hrange]
    exact (Nat.card_congr (Subgroup.topEquiv.toEquiv.trans Multiplicative.toAdd)).trans (by simp)
  exact ⟨G₀, hG₀_subloop, hN, hG₀_group, hV4, g₀, hmul_coe, hone_coe, hcard, hcen_G₀, hg₀_cen, ⟨e'⟩⟩

private theorem mulEquiv_mem_center_iff {M : Type v} [Loop M] (e : L ≃* M) (x : L) :
    x ∈ center L ↔ e x ∈ center M := by
  have hassoc : ∀ a b c : L, (a * b) * c = a * (b * c) ↔
      (e a * e b) * e c = e a * (e b * e c) := fun a b c ↦ by
    have hl : e ((a * b) * c) = (e a * e b) * e c := by simp [map_mul]
    have hr : e (a * (b * c)) = e a * (e b * e c) := by simp [map_mul]
    rw [← hl, ← hr, e.injective.eq_iff]
  refine ⟨fun ⟨hn, hc⟩ ↦ ⟨mem_nucleus_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩,
      fun ⟨hn, hc⟩ ↦ ⟨mem_nucleus_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro u v
    simpa [MulEquiv.apply_symm_apply] using
      (hassoc x (e.symm u) (e.symm v)).mp ((mem_nucleus_iff.mp hn).1 _ _)
  · intro u v
    simpa [MulEquiv.apply_symm_apply] using
      (hassoc (e.symm u) x (e.symm v)).mp ((mem_nucleus_iff.mp hn).2.1 _ _)
  · intro u v
    simpa [MulEquiv.apply_symm_apply] using
      (hassoc (e.symm u) (e.symm v) x).mp ((mem_nucleus_iff.mp hn).2.2 _ _)
  · intro u
    simpa [map_mul, MulEquiv.apply_symm_apply] using congrArg e (hc (e.symm u))
  · intro u v
    exact (hassoc x u v).mpr ((mem_nucleus_iff.mp hn).1 (e u) (e v))
  · intro u v
    exact (hassoc u x v).mpr ((mem_nucleus_iff.mp hn).2.1 (e u) (e v))
  · intro u v
    exact (hassoc u v x).mpr ((mem_nucleus_iff.mp hn).2.2 (e u) (e v))
  · intro u
    exact e.injective (by simpa only [map_mul] using hc (e u))

/-- Every nonassociative RA-loop `L` is multiplicatively isomorphic to a Chein loop
`CheinLoop G hV4 g₀` for some group `G` with Klein-four central quotient and `g₀ ∈ Z(G)`. -/
theorem IsRALoop.exists_cheinLoop_mulEquiv (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) :
    ∃ (G : Type u) (_ : Group G) (hV4 : IsKleinFourCentralQuotient G) (g₀ : G),
      g₀ ∈ Subgroup.center G ∧ Nonempty (L ≃* CheinLoop G hV4 g₀) := by
  obtain ⟨G₀, _, _, hG₀, hV4, g₀, _, _, _, _, hg₀, ⟨e⟩⟩ :=
    hRA.exists_subloop_cheinLoop_mulEquiv hna
  exact ⟨↥G₀, hG₀, hV4, g₀, hg₀, ⟨e⟩⟩

/-- The center `center L` of any nonassociative RA-loop `L` has index `8`:
`Nat.card (Loop.Quotient (center L) isNormalSubloop_center) = 8`. -/
theorem IsRALoop.card_quotient_center_eq_eight (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) :
    Nat.card (Loop.Quotient (center L) isNormalSubloop_center) = 8 := by
  obtain ⟨G, _, hV4, g₀, hg₀, ⟨e⟩⟩ := hRA.exists_cheinLoop_mulEquiv hna
  let qEquiv : Loop.Quotient (center L) isNormalSubloop_center ≃
      Loop.Quotient (center (CheinLoop G hV4 g₀)) isNormalSubloop_center :=
    { toFun := Loop.Quotient.lift isNormalSubloop_center
        ((Loop.Quotient.mk' isNormalSubloop_center).comp e.toMonoidHom)
        fun x hx ↦ (Loop.Quotient.mk'_eq_one_iff _).mpr ((mulEquiv_mem_center_iff e x).mp hx)
      invFun := Loop.Quotient.lift isNormalSubloop_center
        ((Loop.Quotient.mk' isNormalSubloop_center).comp e.symm.toMonoidHom)
        fun y hy ↦ (Loop.Quotient.mk'_eq_one_iff _).mpr ((mulEquiv_mem_center_iff e.symm y).mp hy)
      left_inv := Loop.Quotient.ind _ fun x ↦ by
        simp only [Loop.Quotient.lift_mk', MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply]
      right_inv := Loop.Quotient.ind _ fun y ↦ by
        simp only [Loop.Quotient.lift_mk', MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply] }
  exact (Nat.card_congr qEquiv).trans (CheinLoop.card_quotient_center_eq_eight hg₀)

/-- For any nonassociative RA-loop `L`, `Nat.card L = 8 * Nat.card (center L)`. -/
theorem IsRALoop.card_eq_eight_mul_card_center (hRA : IsRALoop L)
    (hna : ¬ ∀ x y z : L, (x * y) * z = x * (y * z)) :
    Nat.card L = 8 * Nat.card (center L) := by
  obtain ⟨G₀, _, _, hG₀, hV4, g₀, _, _, _, _, hg₀, ⟨e⟩⟩ :=
    hRA.exists_subloop_cheinLoop_mulEquiv hna
  have hL : Nat.card L = 2 * Nat.card G₀ :=
    (Nat.card_congr e.toEquiv).trans CheinLoop.nat_card_eq
  have hGcard : Nat.card G₀ = 4 * Nat.card (Subgroup.center G₀) := by
    have _ := hV4.isKleinFour
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G₀),
      IsKleinFour.card_four]
  have hc1 : center L ≃ center (CheinLoop G₀ hV4 g₀) :=
    { toFun := fun z ↦ ⟨e z.val, (mulEquiv_mem_center_iff e z.val).mp z.property⟩
      invFun := fun z ↦ ⟨e.symm z.val, (mulEquiv_mem_center_iff e (e.symm z.val)).mpr
        (by simp [z.property])⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val) }
  have hc2 : center (CheinLoop G₀ hV4 g₀) ≃ Subgroup.center G₀ :=
    { toFun := fun z ↦ ⟨z.val.fst, ((CheinLoop.mem_center_iff hg₀ z.val).mp z.property).2⟩
      invFun := fun z ↦ ⟨⟨z.val, false⟩, (CheinLoop.mem_center_iff hg₀ _).mpr ⟨rfl, z.property⟩⟩
      left_inv := fun ⟨⟨f, s⟩, hz⟩ ↦ Subtype.ext <| CheinLoop.ext rfl <|
        ((CheinLoop.mem_center_iff hg₀ ⟨f, s⟩).mp hz).1.symm
      right_inv := fun _ ↦ rfl }
  have hcen : Nat.card (center L) = Nat.card (Subgroup.center G₀) :=
    Nat.card_congr (hc1.trans hc2)
  rw [hL, hGcard, hcen]; ring

section Witnesses

/-- Concrete `16`-element witness on `OctonionUnitLoop` verifying the Jespers–Leal–Milies
nuclear, index-`8`, cardinality, and Chein-loop decomposition theorems. -/
theorem OctonionUnitLoop.structure_witness :
    nucleus OctonionUnitLoop = center OctonionUnitLoop ∧
      Nat.card (Loop.Quotient (center OctonionUnitLoop) isNormalSubloop_center) = 8 ∧
      Nat.card (center OctonionUnitLoop) = 2 ∧
      ∃ (G : Type) (_ : Group G) (hV4 : IsKleinFourCentralQuotient G) (g₀ : G),
        g₀ ∈ Subgroup.center G ∧ Nonempty (OctonionUnitLoop ≃* CheinLoop G hV4 g₀) := by
  let eqv : OctonionUnitLoop ≃ Bool × Fin 8 :=
    ⟨fun x ↦ (x.neg, x.idx), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ : Finite OctonionUnitLoop := Finite.of_equiv _ eqv.symm
  have hcard : Nat.card OctonionUnitLoop = 16 := by
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Nat.card_eq_fintype_card (α := Fin 8)]
    simp
  have h8 := OctonionUnitLoop.isRALoop.card_eq_eight_mul_card_center OctonionUnitLoop.not_mul_assoc
  have hcen : Nat.card (center OctonionUnitLoop) = 2 := by omega
  exact ⟨OctonionUnitLoop.isRALoop.nucleus_eq_center OctonionUnitLoop.not_mul_assoc,
    OctonionUnitLoop.isRALoop.card_quotient_center_eq_eight OctonionUnitLoop.not_mul_assoc,
    hcen, OctonionUnitLoop.isRALoop.exists_cheinLoop_mulEquiv OctonionUnitLoop.not_mul_assoc⟩

end Witnesses

end StructureTheorem

end Loop
