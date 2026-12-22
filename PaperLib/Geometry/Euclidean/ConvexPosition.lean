module

public import PaperLib.Geometry.Euclidean.CupCap.Ramsey
public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.Convex.Independent

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Planar Convex Position and Polygon / Cup–Cap Convexity

This module develops convex-position geometry in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` and bridges it with `Polygon.IsStrictlyPosConvex` and planar cups
and caps (`EuclideanGeometry.IsCup`, `EuclideanGeometry.IsCap`):

* **Planar convex position**: `EuclideanGeometry.IsInPlanarConvexPosition`,
  `EuclideanGeometry.HasConvexNGon`, `EuclideanGeometry.IsPolygonFree`, invariance under
  translations and invertible affine equivalences, equivalence with `ConvexIndependent ℝ` on
  `EuclideanSpace ℝ (Fin 2)`, small-cardinality characterizations, and the polygon bridge
  `Polygon.IsStrictlyPosConvex.isInPlanarConvexPosition` and
  `Polygon.IsStrictlyPosConvex.hasConvexNGon`.
* **Convexity of cups and caps**: every cup sequence (`EuclideanGeometry.IsCupSeq`) and cap
  sequence (`EuclideanGeometry.IsCapSeq`) is convexly independent, every finite cup or cap is in
  convex position, and any planar set containing a $k$-cup or $\ell$-cap contains a convex
  $k$-gon or $\ell$-gon.

## Main declarations

* `EuclideanGeometry.IsInPlanarConvexPosition`, `EuclideanGeometry.HasConvexNGon`,
  `EuclideanGeometry.IsPolygonFree`,
  `EuclideanGeometry.isInPlanarConvexPosition_iff_convexIndependent`,
  `EuclideanGeometry.isInPlanarConvexPosition_image_affineEquiv_iff`,
  `EuclideanGeometry.isInPlanarConvexPosition_triple_iff_not_collinear`,
  `EuclideanGeometry.hasConvexNGon_image_affineEquiv_iff`,
  `EuclideanGeometry.hasConvexNGon_three_of_inAffineGeneralPosition`.
* `Polygon.IsStrictlyPosConvex.convexIndependent`,
  `Polygon.IsStrictlyPosConvex.inAffineGeneralPosition`,
  `Polygon.IsStrictlyPosConvex.isInPlanarConvexPosition`,
  `Polygon.IsStrictlyPosConvex.hasConvexNGon`.
* `EuclideanGeometry.IsCupSeq.convexIndependent`, `EuclideanGeometry.IsCapSeq.convexIndependent`,
  `EuclideanGeometry.IsCup.isInPlanarConvexPosition`,
  `EuclideanGeometry.IsCap.isInPlanarConvexPosition`,
  `EuclideanGeometry.HasCup.hasConvexNGon`, `EuclideanGeometry.HasCap.hasConvexNGon`.

## References

* Gábor Damásdi, Zichao Dong, Manfred Scheucher, Ji Zeng, *Saturation results around the
  Erdős–Szekeres problem*, arXiv:2312.01223 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Polygon

open EuclideanGeometry

section StrictlyPosConvexBridge

variable {n : ℕ}

/-- All vertices of a strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` form a
convexly independent family. -/
theorem IsStrictlyPosConvex.convexIndependent
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h : poly.IsStrictlyPosConvex o) :
    ConvexIndependent ℝ poly.vertices := by
  have hc : ConvexIndependent ℝ
      ((↑) : (poly.hull ℝ).extremePoints ℝ → EuclideanSpace ℝ (Fin 2)) :=
    (poly.convex_hull ℝ).convexIndependent_extremePoints
  rw [h.extremePoints_hull, vertexSet_def] at hc
  exact (h.injective.convexIndependent_iff_set).mp hc

/-- No three vertices of a strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` are
collinear, so `poly.vertexSet` is in affine general position. -/
theorem IsStrictlyPosConvex.inAffineGeneralPosition
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h : poly.IsStrictlyPosConvex o) :
    EuclideanSpace.InAffineGeneralPosition poly.vertexSet := by
  rw [inAffineGeneralPosition_fin_two_iff_not_collinear]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hik hjk
  rw [← affineIndependent_iff_not_collinear_set,
    ← o.areaForm_ne_zero_iff_affineIndependent]
  have hi : i ≠ j := fun heq ↦ hij (congrArg poly heq)
  have hj : j ≠ k := fun heq ↦ hjk (congrArg poly heq)
  have hk : i ≠ k := fun heq ↦ hik (congrArg poly heq)
  have hcyc : ∀ a b c : EuclideanSpace ℝ (Fin 2),
      o.areaForm (b - a) (c - a) = 0 ↔ o.areaForm (c - b) (a - b) = 0 := by
    intro a b c
    have hsum : o.areaForm (b - a) (c - a) = o.areaForm (c - b) (a - b) := by
      have h1 : b - a = -(a - b) := (neg_sub a b).symm
      have h2 : c - a = (c - b) - (a - b) := by abel
      rw [h1, h2, map_neg, LinearMap.neg_apply, map_sub,
        o.areaForm_apply_self, sub_zero, o.areaForm_swap, neg_neg]
    rw [hsum]
  have hne_fin : ∀ {a b c : Fin n}, a < b → b < c →
      o.areaForm (poly b - poly a) (poly c - poly a) ≠ 0 := by
    intro a b c hab hbc
    have hn3 : 3 ≤ n := h.three_le
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    subst hm
    have hshift : ∀ (t : ℕ) (r : Fin (m + 3)),
        (Polygon.rotate^[t] poly) r = poly (⟨t % (m + 3), Nat.mod_lt _ (by omega)⟩ + r) := by
      intro t
      induction t with
      | zero =>
        intro r; simp
      | succ t ih =>
        intro r
        rw [Function.iterate_succ_apply', rotate_apply, ih]
        congr 1
        refine Fin.ext ?_
        rw [finRotate_apply, Fin.val_add, Fin.val_add, Fin.val_add]
        dsimp only
        rw [Fin.val_one, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod]
        rw [Nat.add_comm r.val 1, ← Nat.add_assoc]
    let poly' : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 3) := Polygon.rotate^[a.val] poly
    have h' : poly'.IsStrictlyPosConvex o := by
      have aux : ∀ t : ℕ, (Polygon.rotate^[t] poly).IsStrictlyPosConvex o := by
        intro t
        induction t with
        | zero => exact h
        | succ t ih =>
          simpa [Function.iterate_succ_apply'] using
            (isStrictlyPosConvex_rotate_iff o (Polygon.rotate^[t] poly)).mpr ih
      exact aux a.val
    let b' : Fin (m + 3) := ⟨b.val - a.val, by omega⟩
    let c' : Fin (m + 3) := ⟨c.val - a.val, by omega⟩
    have hb'_pos : 0 < b'.val := by change 0 < b.val - a.val; omega
    have hb'c' : b' < c' := Fin.mk_lt_mk.mpr (by omega)
    have hpos := h'.areaForm_vsub_zero_pos hb'_pos hb'c'
    have hp0 : poly' 0 = poly a := by
      simp only [poly', hshift, Nat.mod_eq_of_lt a.isLt]
      congr 1; ext; simp
    have hpb : poly' b' = poly b := by
      simp only [poly', hshift, Nat.mod_eq_of_lt a.isLt]
      congr 1; ext; simp only [Fin.val_add, b']; rw [Nat.add_sub_cancel' hab.le,
        Nat.mod_eq_of_lt b.isLt]
    have hpc : poly' c' = poly c := by
      simp only [poly', hshift, Nat.mod_eq_of_lt a.isLt]
      congr 1; ext; simp only [Fin.val_add, c']
      rw [Nat.add_sub_cancel' (hab.trans hbc).le, Nat.mod_eq_of_lt c.isLt]
    have heq0 : o.areaForm (poly' b' -ᵥ poly' 0) (poly' c' -ᵥ poly' 0) =
        o.areaForm (poly b - poly a) (poly c - poly a) := by
      rw [hp0, hpb, hpc]; rfl
    rw [heq0] at hpos
    exact hpos.ne'
  have hswap : ∀ u v : EuclideanSpace ℝ (Fin 2),
      o.areaForm u v ≠ 0 ↔ o.areaForm v u ≠ 0 := fun u v ↦ by
    rw [o.areaForm_swap, neg_ne_zero]
  intro hzero
  change o.areaForm (poly j - poly i) (poly k - poly i) = 0 at hzero
  rcases lt_or_gt_of_ne hi with hij' | hji'
  · rcases lt_or_gt_of_ne hj with hjk' | hkj'
    · exact hne_fin hij' hjk' hzero
    · rcases lt_or_gt_of_ne hk with hik' | hki'
      · exact (hswap _ _).mp (hne_fin hik' hkj') hzero
      · exact hne_fin hki' hij' ((hcyc (poly j) (poly k) (poly i)).mp
          ((hcyc (poly i) (poly j) (poly k)).mp hzero))
  · rcases lt_or_gt_of_ne hk with hik' | hki'
    · exact (hswap _ _).mp (hne_fin hji' hik') ((hcyc (poly i) (poly j) (poly k)).mp hzero)
    · rcases lt_or_gt_of_ne hj with hjk' | hkj'
      · exact hne_fin hjk' hki' ((hcyc (poly i) (poly j) (poly k)).mp hzero)
      · exact (hswap _ _).mp (hne_fin hkj' hji')
          ((hcyc (poly j) (poly k) (poly i)).mp ((hcyc (poly i) (poly j) (poly k)).mp hzero))

end StrictlyPosConvexBridge

end Polygon

namespace EuclideanGeometry

open scoped EuclideanSpace

/-! ### Planar Convex Position, Convex n-gons, and Polygon-Freeness -/

section ConvexPosition

/-- A subset $S \subseteq \mathbb{R}^2$ is in **convex position** if it is in affine general
position and convexly independent (no point of $S$ lies in the convex hull of the remaining
points). -/
def IsInPlanarConvexPosition (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  EuclideanSpace.InAffineGeneralPosition S ∧
    ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2))

theorem isInPlanarConvexPosition_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsInPlanarConvexPosition S =
      (EuclideanSpace.InAffineGeneralPosition S ∧
        ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2))) := by rfl

@[grind =]
theorem isInPlanarConvexPosition_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsInPlanarConvexPosition S ↔
      EuclideanSpace.InAffineGeneralPosition S ∧
        ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2)) := Iff.rfl

theorem IsInPlanarConvexPosition.inAffineGeneralPosition {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsInPlanarConvexPosition S) : EuclideanSpace.InAffineGeneralPosition S := hS.1

theorem IsInPlanarConvexPosition.convexIndependent {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsInPlanarConvexPosition S) :
    ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2)) := hS.2

/-- Convex position is hereditary under subsets. -/
theorem IsInPlanarConvexPosition.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₂ : IsInPlanarConvexPosition S₂) (hsub : S₁ ⊆ S₂) : IsInPlanarConvexPosition S₁ :=
  ⟨hS₂.1.subset hsub, hS₂.2.mono hsub⟩

/-- A subset $S \subseteq \mathbb{R}^2$ in convex position cannot contain three distinct points
on an affine line, so `ConvexIndependent` alone already implies `IsInPlanarConvexPosition` in
$\mathbb{R}^2$. -/
theorem isInPlanarConvexPosition_iff_convexIndependent (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsInPlanarConvexPosition S ↔ ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [inAffineGeneralPosition_fin_two_iff_not_collinear]
  intro p hp q hq r hr hpq hpr hqr hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨x₀, v, hv⟩
  obtain ⟨tp, htp⟩ := hv p (by simp)
  obtain ⟨tq, htq⟩ := hv q (by simp)
  obtain ⟨tr, htr⟩ := hv r (by simp)
  have hmem_seg : ∀ a b c : EuclideanSpace ℝ (Fin 2), a ∈ S → b ∈ S → c ∈ S →
      a ≠ b → a ≠ c → b ≠ c →
      ∀ ta tb tc : ℝ, a = ta • v +ᵥ x₀ → b = tb • v +ᵥ x₀ → c = tc • v +ᵥ x₀ →
      ta ≤ tb → tb ≤ tc → False := by
    intro a b c ha hb hc hab hac hbc ta tb tc hae hbe hce htab htbc
    have hlt : ta < tc :=
      lt_of_le_of_ne (htab.trans htbc) fun heq ↦ hac (by rw [hae, hce, heq])
    have hdenom : 0 < tc - ta := sub_pos.mpr hlt
    let s : ℝ := (tb - ta) / (tc - ta)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr htab) hdenom.le
    have hs1 : s ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right htbc ta)
    have hseg : b ∈ segment ℝ a c := by
      rw [segment_eq_image]
      refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
      have htb_eq : (1 - s) * ta + s * tc = tb := by
        dsimp [s]; field_simp [hdenom.ne']; ring
      calc (1 - s) • a + s • c
          = (1 - s) • (ta • v + x₀) + s • (tc • v + x₀) := by rw [hae, hce]; rfl
        _ = ((1 - s) * ta + s * tc) • v + ((1 - s) + s) • x₀ := by
            simp only [smul_add, add_smul, mul_smul]; abel
        _ = tb • v + x₀ := by rw [htb_eq, sub_add_cancel, one_smul]
        _ = b := hbe.symm
    have hch : b ∈ convexHull ℝ (S \ {b}) := by
      rw [← convexHull_pair a c] at hseg
      exact convexHull_mono (fun z hz ↦ by
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl
        · exact ⟨ha, hab⟩
        · exact ⟨hc, hbc.symm⟩) hseg
    exact (convexIndependent_set_iff_notMem_convexHull_sdiff.mp h) b hb hch
  rcases le_total tp tq with h1 | h1 <;>
    rcases le_total tq tr with h2 | h2 <;>
    rcases le_total tp tr with h3 | h3
  · exact hmem_seg p q r hp hq hr hpq hpr hqr tp tq tr htp htq htr h1 h2
  · exact hmem_seg r p q hr hp hq hpr.symm hqr.symm hpq tr tp tq htr htp htq h3 h1
  · exact hmem_seg p r q hp hr hq hpr hpq hqr.symm tp tr tq htp htr htq h3 h2
  · exact hmem_seg r p q hr hp hq hpr.symm hqr.symm hpq tr tp tq htr htp htq h3 h1
  · exact hmem_seg q p r hq hp hr hpq.symm hqr hpr tq tp tr htq htp htr h1 h3
  · exact hmem_seg q r p hq hr hp hqr hpq.symm hpr.symm tq tr tp htq htr htp h2 h3
  · exact hmem_seg q p r hq hp hr hpq.symm hqr hpr tq tp tr htq htp htr h1 h3
  · exact hmem_seg r q p hr hq hp hqr.symm hpr.symm hpq.symm tr tq tp htr htq htp h2 h1

private lemma affineMap_image_convexIndependent_iff
    {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ConvexIndependent ℝ ((↑) : (e '' S) → EuclideanSpace ℝ (Fin 2)) ↔
      ConvexIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2)) := by
  have hfwd : ∀ (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : Set (EuclideanSpace ℝ (Fin 2))),
      ConvexIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin 2)) →
      ConvexIndependent ℝ ((↑) : (f '' A) → EuclideanSpace ℝ (Fin 2)) := by
    intro f A hA
    rw [convexIndependent_set_iff_notMem_convexHull_sdiff] at hA ⊢
    rintro _ ⟨x, hx, rfl⟩ hmem
    have himg : f '' A \ {f x} = f '' (A \ {x}) := by
      ext z; constructor
      · rintro ⟨⟨a, ha, rfl⟩, hne⟩
        exact ⟨a, ⟨ha, fun hax ↦ hne (congrArg f hax)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hax⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, fun hfa ↦ hax (f.injective hfa)⟩
    have himg' : f.toAffineMap '' (A \ {x}) = f '' (A \ {x}) := rfl
    rw [himg, ← himg', ← AffineMap.image_convexHull f.toAffineMap] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hA x hx (f.injective hfy ▸ hy)
  refine ⟨fun h ↦ ?_, hfwd e S⟩
  have h' := hfwd e.symm (e '' S) h
  rwa [Set.image_image, show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply,
    Set.image_id] at h'

/-- Every invertible affine equivalence on $\mathbb{R}^2$ preserves `IsInPlanarConvexPosition`. -/
@[simp]
theorem isInPlanarConvexPosition_image_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsInPlanarConvexPosition (e '' S) ↔ IsInPlanarConvexPosition S := by
  rw [isInPlanarConvexPosition_iff_convexIndependent,
    isInPlanarConvexPosition_iff_convexIndependent]
  exact affineMap_image_convexIndependent_iff S

/-- Translation preserves `EuclideanGeometry.IsInPlanarConvexPosition`. -/
theorem isInPlanarConvexPosition_image_add_right_iff (S : Set (EuclideanSpace ℝ (Fin 2)))
    (t : EuclideanSpace ℝ (Fin 2)) :
    IsInPlanarConvexPosition ((· + t) '' S) ↔ IsInPlanarConvexPosition S := by
  have he : ((· + t) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) t) := by
    ext x; simp [add_comm]
  rw [he]
  exact isInPlanarConvexPosition_image_affineEquiv_iff _ S

@[simp]
theorem isInPlanarConvexPosition_empty :
    IsInPlanarConvexPosition (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isInPlanarConvexPosition_iff_convexIndependent]
  exact Subsingleton.convexIndependent _

@[simp]
theorem isInPlanarConvexPosition_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    IsInPlanarConvexPosition ({p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isInPlanarConvexPosition_iff_convexIndependent]
  exact Subsingleton.convexIndependent _

@[simp]
theorem isInPlanarConvexPosition_pair (p q : EuclideanSpace ℝ (Fin 2)) :
    IsInPlanarConvexPosition ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases hpq : p = q
  · subst hpq
    rw [Set.pair_eq_singleton]
    exact isInPlanarConvexPosition_singleton p
  · rw [isInPlanarConvexPosition_iff_convexIndependent,
      convexIndependent_set_iff_notMem_convexHull_sdiff]
    intro x hx hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxp | hxq
    · rw [hxp] at hmem
      have hs : ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) \ {p} = {q} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hzp⟩ ↦ h.elim (fun h' ↦ False.elim (hzp h')) id,
          fun h ↦ ⟨Or.inr h, fun hzp ↦ hpq (hzp.symm.trans h)⟩⟩
      rw [hs, convexHull_singleton, Set.mem_singleton_iff] at hmem
      exact hpq hmem
    · rw [hxq] at hmem
      have hs : ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) \ {q} = {p} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hzq⟩ ↦ h.elim id (fun h' ↦ False.elim (hzq h')),
          fun h ↦ ⟨Or.inl h, fun hzq ↦ hpq (h.symm.trans hzq)⟩⟩
      rw [hs, convexHull_singleton, Set.mem_singleton_iff] at hmem
      exact hpq hmem.symm

/-- Three distinct planar points are in convex position iff they are not collinear. -/
theorem isInPlanarConvexPosition_triple_iff_not_collinear {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsInPlanarConvexPosition ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · intro h
    exact (inAffineGeneralPosition_fin_two_iff_not_collinear _).mp h.1 p (by simp) q (by simp)
      r (by simp) hpq hpr hqr
  · intro hnc
    rw [isInPlanarConvexPosition_iff_convexIndependent,
      convexIndependent_set_iff_notMem_convexHull_sdiff]
    have hind : AffineIndependent ℝ ![p, q, r] :=
      affineIndependent_iff_not_collinear_set.mpr hnc
    have hnot_seg : ∀ a b c : EuclideanSpace ℝ (Fin 2),
        AffineIndependent ℝ ![a, b, c] → a ∉ segment ℝ b c := by
      intro a b c habc ha
      have haff : a ∈ affineSpan ℝ ({b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
        convexHull_subset_affineSpan _ (by simpa [convexHull_pair] using ha)
      have hspan : a ∈ affineSpan ℝ ((![a, b, c]) '' (Set.univ \ ({0} : Set (Fin 3)))) := by
        convert haff using 2
        ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and,
          Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
        · rintro (rfl | rfl)
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
      exact habc.notMem_affineSpan_sdiff 0 Set.univ hspan
    intro x hx hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxp | hxq | hxr
    · rw [hxp] at hmem
      have hs : ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) \ {p} = {q, r} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hzp⟩ ↦ h.elim (fun h' ↦ False.elim (hzp h')) id,
          fun h ↦ ⟨Or.inr h, fun hzp ↦ h.elim (fun hq ↦ hpq (hzp.symm.trans hq))
            (fun hr ↦ hpr (hzp.symm.trans hr))⟩⟩
      rw [hs, convexHull_pair] at hmem
      exact hnot_seg p q r hind hmem
    · rw [hxq] at hmem
      have hs : ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) \ {q} = {p, r} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hzq⟩ ↦ h.elim Or.inl
            (fun h' ↦ h'.elim (fun h1 ↦ False.elim (hzq h1)) Or.inr),
          fun h ↦ ⟨h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h')),
            fun hzq ↦ h.elim (fun hp ↦ hpq (hp.symm.trans hzq))
              (fun hr ↦ hqr (hzq.symm.trans hr))⟩⟩
      rw [hs, convexHull_pair] at hmem
      exact hnot_seg q p r hind.comm_left hmem
    · rw [hxr] at hmem
      have hs : ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) \ {r} = {p, q} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hzr⟩ ↦ h.elim Or.inl
            (fun h' ↦ h'.elim Or.inr (fun h1 ↦ False.elim (hzr h1))),
          fun h ↦ ⟨h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h')),
            fun hzr ↦ h.elim (fun hp ↦ hpr (hp.symm.trans hzr))
              (fun hq ↦ hqr (hq.symm.trans hzr))⟩⟩
      rw [hs, convexHull_pair] at hmem
      exact hnot_seg r p q hind.comm_right.comm_left hmem

/-- A subset $S \subseteq \mathbb{R}^2$ **contains a convex $n$-gon** if there exists a finset
$G \subseteq S$ of cardinality $n$ in convex position. -/
def HasConvexNGon (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : Prop :=
  ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
    (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧ G.card = n ∧
      IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2)))

theorem hasConvexNGon_def (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    HasConvexNGon S n =
      ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
        (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧ G.card = n ∧
          IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

@[grind =]
theorem hasConvexNGon_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} :
    HasConvexNGon S n ↔
      ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
        (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧ G.card = n ∧
          IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Containing a convex $n$-gon is monotone with respect to set inclusion. -/
theorem HasConvexNGon.mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (h : HasConvexNGon S₁ n) (hsub : S₁ ⊆ S₂) : HasConvexNGon S₂ n := by
  rcases h with ⟨G, hGS, hcard, hconv⟩
  exact ⟨G, hGS.trans hsub, hcard, hconv⟩

/-- Containing a convex $n$-gon implies containing a convex $m$-gon for every $m \le n$. -/
theorem HasConvexNGon.anti_length {S : Set (EuclideanSpace ℝ (Fin 2))} {m n : ℕ}
    (h : HasConvexNGon S n) (hmn : m ≤ n) : HasConvexNGon S m := by
  rcases h with ⟨G, hGS, hcard, hconv⟩
  obtain ⟨G', hG'G, hG'card⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hmn)
  exact ⟨G', (Finset.coe_subset.mpr hG'G).trans hGS, hG'card,
    hconv.subset (Finset.coe_subset.mpr hG'G)⟩

@[simp]
theorem hasConvexNGon_image_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    HasConvexNGon (e '' S) n ↔ HasConvexNGon S n := by
  classical
  have aux : ∀ (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : Set (EuclideanSpace ℝ (Fin 2))),
      HasConvexNGon A n → HasConvexNGon (f '' A) n := by
    intro f A ⟨G, hGA, hcard, hconv⟩
    refine ⟨G.image f, ?_, ?_, ?_⟩
    · intro x hx; rw [Finset.coe_image] at hx; rcases hx with ⟨y, hy, rfl⟩
      exact Set.mem_image_of_mem f (hGA hy)
    · rw [Finset.card_image_of_injective _ f.injective, hcard]
    · rw [Finset.coe_image, isInPlanarConvexPosition_image_affineEquiv_iff]; exact hconv
  refine ⟨fun h ↦ ?_, aux e S⟩
  have h' := aux e.symm (e '' S) h
  rwa [Set.image_image, show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply,
    Set.image_id] at h'

/-- Translation preserves `EuclideanGeometry.HasConvexNGon`. -/
theorem hasConvexNGon_image_add_right_iff (S : Set (EuclideanSpace ℝ (Fin 2)))
    (t : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    HasConvexNGon ((· + t) '' S) n ↔ HasConvexNGon S n := by
  have he : ((· + t) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) t) := by
    ext x; simp [add_comm]
  rw [he]
  exact hasConvexNGon_image_affineEquiv_iff _ S n

@[simp]
theorem hasConvexNGon_zero (S : Set (EuclideanSpace ℝ (Fin 2))) : HasConvexNGon S 0 :=
  ⟨∅, by simp, Finset.card_empty, by simp⟩

@[simp]
theorem hasConvexNGon_one_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    HasConvexNGon S 1 ↔ S.Nonempty := by
  constructor
  · rintro ⟨G, hGS, hcard, _⟩
    have hpos : 0 < G.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, hGS hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨{x}, by simpa using hx, Finset.card_singleton x, by simp⟩

/-- A planar set contains a convex $2$-gon iff it contains two distinct points. -/
theorem hasConvexNGon_two_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    HasConvexNGon S 2 ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q := by
  classical
  constructor
  · rintro ⟨G, hGS, hcard, _⟩
    obtain ⟨p, q, hpq, hG⟩ := Finset.card_eq_two.mp hcard
    subst hG
    exact ⟨p, hGS (by simp), q, hGS (by simp), hpq⟩
  · rintro ⟨p, hp, q, hq, hpq⟩
    refine ⟨{p, q}, ?_, Finset.card_pair hpq, by simp⟩
    intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption

/-- Any finite planar set of at least three points in affine general position contains a
convex $3$-gon. -/
theorem hasConvexNGon_three_of_inAffineGeneralPosition {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hcard : 3 ≤ P.card) :
    HasConvexNGon (P : Set (EuclideanSpace ℝ (Fin 2))) 3 := by
  classical
  obtain ⟨G, hGP, hGcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hGcard
  have hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (inAffineGeneralPosition_fin_two_iff_not_collinear _).mp hP p (hGP (by simp))
      q (hGP (by simp)) r (hGP (by simp)) hpq hpr hqr
  refine ⟨{p, q, r}, Finset.coe_subset.mpr hGP, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
  · simpa using (isInPlanarConvexPosition_triple_iff_not_collinear hpq hpr hqr).mpr hnc

/-- A subset $S \subseteq \mathbb{R}^2$ is **polygon-free** (or **$n$-gon-free**) if it contains
no $n$-element subset in convex position. -/
def IsPolygonFree (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : Prop :=
  ¬ HasConvexNGon S n

theorem isPolygonFree_def (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    IsPolygonFree S n = ¬ HasConvexNGon S n := by rfl

@[grind =]
theorem isPolygonFree_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} :
    IsPolygonFree S n ↔ ¬ HasConvexNGon S n := Iff.rfl

/-- Polygon-freeness is hereditary under subsets. -/
theorem IsPolygonFree.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (h : IsPolygonFree S₂ n) (hsub : S₁ ⊆ S₂) : IsPolygonFree S₁ n :=
  fun h1 ↦ h (h1.mono hsub)

@[simp]
theorem isPolygonFree_image_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    IsPolygonFree (e '' S) n ↔ IsPolygonFree S n := by
  simp only [isPolygonFree_iff, hasConvexNGon_image_affineEquiv_iff]

end ConvexPosition

end EuclideanGeometry

namespace Polygon

open EuclideanGeometry

section StrictlyPosConvexConvexPosition

variable {n : ℕ}

/-- The vertex set of every strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` is
in convex position. -/
theorem IsStrictlyPosConvex.isInPlanarConvexPosition
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h : poly.IsStrictlyPosConvex o) :
    IsInPlanarConvexPosition poly.vertexSet :=
  ⟨h.inAffineGeneralPosition, (h.injective.convexIndependent_iff_set).mpr h.convexIndependent⟩

/-- The vertex set of every strictly positively convex $n$-gon in `EuclideanSpace ℝ (Fin 2)`
contains a convex $n$-gon. -/
theorem IsStrictlyPosConvex.hasConvexNGon
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h : poly.IsStrictlyPosConvex o) :
    HasConvexNGon poly.vertexSet n := by
  classical
  refine ⟨Finset.univ.image poly.vertices, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    exact hx
  · rw [Finset.card_image_of_injective _ h.injective, Finset.card_fin]
  · have hset : ((Finset.univ.image poly.vertices : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))) = poly.vertexSet := by
      ext x; simp [vertexSet_def]
    rw [hset]
    exact h.isInPlanarConvexPosition

end StrictlyPosConvexConvexPosition

end Polygon

namespace EuclideanGeometry

open scoped EuclideanSpace

/-! ### Convex Position of Cups and Caps -/

section CupCapConvexPosition

/-- Every cup sequence `p : Fin k → EuclideanSpace ℝ (Fin 2)` is convexly independent. -/
theorem IsCupSeq.convexIndependent {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) : ConvexIndependent ℝ p := by
  rw [convexIndependent_iff_finset]
  intro s j hj
  rw [@Finset.coe_image _ _ (Classical.decEq _) p s] at hj
  by_contra hjs
  rcases eq_or_lt_of_le (Nat.zero_le j.val) with hj0 | hjpos
  · have hsub : p '' (s : Set (Fin k)) ⊆
        {x : EuclideanSpace ℝ (Fin 2) | (p j) 0 < x 0} := by
      rintro _ ⟨i, hi, rfl⟩
      have hij : j < i :=
        lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by rw [← hj0]; exact Nat.zero_le _))
          (fun heq ↦ hjs (heq ▸ hi))
      exact hp.1 hij
    have hcvx : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | (p j) 0 < x 0} :=
      (convex_Ioi ((p j) 0)).linear_preimage (EuclideanSpace.projₗ 0)
    exact lt_irrefl ((p j) 0) (convexHull_min hsub hcvx hj)
  · by_cases hjlast : j.val + 1 = k
    · have hsub : p '' (s : Set (Fin k)) ⊆
          {x : EuclideanSpace ℝ (Fin 2) | x 0 < (p j) 0} := by
        rintro _ ⟨i, hi, rfl⟩
        have hij : i < j := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by omega))
          (fun heq ↦ hjs (heq ▸ hi))
        exact hp.1 hij
      have hcvx : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 < (p j) 0} :=
        (convex_Iio ((p j) 0)).linear_preimage (EuclideanSpace.projₗ 0)
      exact lt_irrefl ((p j) 0) (convexHull_min hsub hcvx hj)
    · let a : Fin k := ⟨j.val - 1, by omega⟩
      let b : Fin k := ⟨j.val + 1, by omega⟩
      have haj : a < j := Fin.mk_lt_mk.mpr (by omega)
      have hjb : j < b := Fin.mk_lt_mk.mpr (by omega)
      have hab : (p a) 0 < (p b) 0 := hp.1 (haj.trans hjb)
      let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
        AffineMap.mk' (fun x ↦ stdPlaneOrientation.areaForm (p b - p a) (x - p a))
          (stdPlaneOrientation.areaForm (p b - p a)) (p a) fun x ↦ by simp
      have hφ_j : φ (p j) < 0 :=
        (strictBelowLine_iff_areaForm_neg hab).mp (hp.strictBelowLine_between haj hjb)
      have hφ_nonneg : ∀ i ∈ s, 0 ≤ φ (p i) := by
        intro i hi
        have hij : i ≠ j := fun heq ↦ hjs (heq ▸ hi)
        rcases lt_or_gt_of_ne hij with hij' | hji'
        · rcases lt_or_eq_of_le (Nat.le_pred_of_lt hij') with hia | hia
          · have hia' : i < a := Fin.mk_lt_mk.mpr hia
            exact ((strictAboveLine_iff_areaForm_pos hab).mp
              (hp.strictAboveLine_left hia' (haj.trans hjb))).le
          · have hia' : i = a := Fin.ext hia
            subst hia'; simp [φ]
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hji') with hbi | hbi
          · have hbi' : b < i := Fin.mk_lt_mk.mpr hbi
            exact ((strictAboveLine_iff_areaForm_pos hab).mp
              (hp.strictAboveLine_right (haj.trans hjb) hbi')).le
          · have hbi' : i = b := Fin.ext hbi.symm
            subst hbi'
            have h0 : φ (p b) = 0 := by
              dsimp [φ]
              exact stdPlaneOrientation.areaForm_apply_self _
            exact le_of_eq h0.symm
      have hsub : p '' (s : Set (Fin k)) ⊆ {x | 0 ≤ φ x} := by
        rintro _ ⟨i, hi, rfl⟩
        exact hφ_nonneg i hi
      have hmem : 0 ≤ φ (p j) :=
        convexHull_min hsub ((convex_Ici 0).affine_preimage φ) hj
      linarith

private noncomputable def planarReflectYLinear :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := planarReflectY
  map_add' x y := ext_fin_two.mpr ⟨by simp, by simp; ring⟩
  map_smul' c x := ext_fin_two.mpr ⟨by simp, by simp⟩

private noncomputable def planarReflectYEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap planarReflectYLinear planarReflectYLinear
    (LinearMap.ext planarReflectY_involutive)
    (LinearMap.ext planarReflectY_involutive)).toAffineEquiv

/-- Every cap sequence `p : Fin k → EuclideanSpace ℝ (Fin 2)` is convexly independent. -/
theorem IsCapSeq.convexIndependent {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCapSeq p) : ConvexIndependent ℝ p := by
  have hc := ((isCupSeq_planarReflectY_comp_iff p).mpr hp).convexIndependent
  rw [convexIndependent_iff_notMem_convexHull_sdiff] at hc ⊢
  intro i s hmem
  apply hc i s
  have himg : (planarReflectY ∘ p) '' (s \ {i}) =
      planarReflectYEquiv.toAffineMap '' (p '' (s \ {i})) := by
    ext z; simp [planarReflectYEquiv, planarReflectYLinear]
  rw [himg, ← AffineMap.image_convexHull planarReflectYEquiv.toAffineMap]
  refine ⟨p i, hmem, ?_⟩
  simp [planarReflectYEquiv, planarReflectYLinear]

/-- Every finite cup is in convex position. -/
theorem IsCup.isInPlanarConvexPosition {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsCup C) :
    IsInPlanarConvexPosition (C : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hC with ⟨p, hrange, hp⟩
  rw [isInPlanarConvexPosition_iff_convexIndependent, ← hrange]
  exact hp.injective.convexIndependent_iff_set.mpr hp.convexIndependent

/-- Every finite cap is in convex position. -/
theorem IsCap.isInPlanarConvexPosition {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsCap C) :
    IsInPlanarConvexPosition (C : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hC with ⟨p, hrange, hp⟩
  rw [isInPlanarConvexPosition_iff_convexIndependent, ← hrange]
  exact hp.injective.convexIndependent_iff_set.mpr hp.convexIndependent

/-- Any planar set containing a $k$-cup contains a convex $k$-gon. -/
theorem HasCup.hasConvexNGon {S : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (h : HasCup S k) :
    HasConvexNGon S k := by
  rcases h with ⟨C, hCS, hcard, hcup⟩
  exact ⟨C, hCS, hcard, hcup.isInPlanarConvexPosition⟩

/-- Any planar set containing an $\ell$-cap contains a convex $\ell$-gon. -/
theorem HasCap.hasConvexNGon {S : Set (EuclideanSpace ℝ (Fin 2))} {l : ℕ} (h : HasCap S l) :
    HasConvexNGon S l := by
  rcases h with ⟨C, hCS, hcard, hcap⟩
  exact ⟨C, hCS, hcard, hcap.isInPlanarConvexPosition⟩

end CupCapConvexPosition

end EuclideanGeometry
