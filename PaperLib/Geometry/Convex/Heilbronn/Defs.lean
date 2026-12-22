module

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Unit-Area Rectangles, Minimum $k$-Subset Hull Area, and Heilbronn Extremals

Planar unit-area rectangle carriers, $k$-point convex-hull area functionals, Heilbronn extremal
area functions, and regularity of positive-area planar convex sets on
`EuclideanSpace ℝ (Fin 2)` in Lean with standard Lean axioms:

* **Unit coordinate square regularity and unit-area rectangles**: extending
  `EuclideanGeometry.unitCoordSquare` with convexity, compactness, and infinitude, together with
  `EuclideanGeometry.unitRectangle` and `EuclideanGeometry.volumeReal_box`.
* **Minimum $k$-subset convex-hull area**: `EuclideanGeometry.minHullArea` measuring the minimum
  planar Lebesgue area over $k$-element subsets $S \subseteq P$, with attainment, monotonicity,
  container area bounds, and affine scaling
  (`EuclideanGeometry.volumeReal_convexHull_image_affineMap`,
  `EuclideanGeometry.minHullArea_image_affineMap`).
* **Heilbronn extremals and monotonicity**: `EuclideanGeometry.heilbronnArea`,
  `EuclideanGeometry.heilbronnSquare`, `EuclideanGeometry.heilbronnRect`, and
  `EuclideanGeometry.heilbronnConvex` with nonnegativity, boundedness/nonemptiness of defining
  suprema, unit upper bounds, point-count monotonicity (`*_mono`), affine rescaling
  (`heilbronnArea_le_mul_heilbronnConvex`, `heilbronnArea_box_le_mul_heilbronnRect`), and the
  domain hierarchy `heilbronnSquare k n ≤ heilbronnRect k n ≤ heilbronnConvex k n`.
* **Positive-area planar convex sets**: `Convex.nullMeasurableSet_of_volumeReal_pos`,
  `Convex.infinite_of_volumeReal_pos`, and `Convex.isBounded_of_volumeReal_pos`.

## Main declarations

* `EuclideanGeometry.volumeReal_box`, `EuclideanGeometry.convex_unitCoordSquare`,
  `EuclideanGeometry.isCompact_unitCoordSquare`, `EuclideanGeometry.infinite_unitCoordSquare`,
  `EuclideanGeometry.unitRectangle`.
* `EuclideanGeometry.minHullArea`, `EuclideanGeometry.exists_mem_powersetCard_minHullArea_eq`,
  `EuclideanGeometry.minHullArea_mono`, `EuclideanGeometry.volumeReal_convexHull_image_affineMap`,
  `EuclideanGeometry.minHullArea_image_affineMap`.
* `EuclideanGeometry.heilbronnArea`, `EuclideanGeometry.heilbronnSquare`,
  `EuclideanGeometry.heilbronnRect`, `EuclideanGeometry.heilbronnConvex`,
  `EuclideanGeometry.heilbronnSquare_le_heilbronnRect`,
  `EuclideanGeometry.heilbronnRect_le_heilbronnConvex`,
  `EuclideanGeometry.heilbronnArea_mono`, `EuclideanGeometry.heilbronnSquare_mono`,
  `EuclideanGeometry.heilbronnRect_mono`, `EuclideanGeometry.heilbronnConvex_mono`,
  `EuclideanGeometry.heilbronnArea_le_mul_heilbronnConvex`,
  `EuclideanGeometry.heilbronnArea_box_le_mul_heilbronnRect`.
* `Convex.nullMeasurableSet_of_volumeReal_pos`, `Convex.infinite_of_volumeReal_pos`,
  `Convex.isBounded_of_volumeReal_pos`.

## References

* Rishikesh Gajjala, Jayanth Ravi, *Improved upper bounds for the Heilbronn's Problem for
  $k$-gons*, arXiv:2405.12945 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open MeasureTheory Metric Set

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Boxes, Unit Square Regularity, and Unit-Area Rectangles -/

section PlanarBoxes

/-- Real-valued planar Lebesgue measure of $[a, b] \times [c, d]$ for $a \le b$ and $c \le d$. -/
theorem volumeReal_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} =
      (b - a) * (d - c) := by
  rw [measureReal_def, volume_box, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private lemma isClosed_box (a b c d : ℝ) :
    IsClosed {p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma isCompact_box (a b c d : ℝ) :
    IsCompact {p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} := by
  have himg : {p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} =
      (fun q : ℝ × ℝ ↦ planarPoint q.1 q.2) '' (Icc a b ×ˢ Icc c d) := by
    ext p
    refine ⟨fun hp ↦ ⟨(p 0, p 1), hp, planarPoint_eta p⟩, ?_⟩
    rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Set.mem_ofPred_eq, planarPoint_apply_zero, planarPoint_apply_one]
    exact ⟨hxy.1, hxy.2⟩
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_planarPoint

private lemma convex_box (a b c d : ℝ) :
    Convex ℝ {p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} := by
  intro p hp q hq u v hu hv huv
  exact ⟨convex_Icc a b hp.1 hq.1 hu hv huv, convex_Icc c d hp.2 hq.2 hu hv huv⟩

private lemma infinite_box {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ({p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d}).Infinite := by
  have hinj : InjOn (fun x : ℝ ↦ planarPoint x c) (Icc a b) :=
    fun x _ y _ hxy ↦ (planarPoint_inj.mp hxy).1
  refine ((Icc_infinite hab).image hinj).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq, planarPoint_apply_zero, planarPoint_apply_one]
  exact ⟨hx, left_mem_Icc.mpr hcd.le⟩

/-- `EuclideanGeometry.unitCoordSquare` is compact. -/
theorem isCompact_unitCoordSquare : IsCompact unitCoordSquare := by
  simpa only [unitCoordSquare_def] using isCompact_box 0 1 0 1

/-- `EuclideanGeometry.unitCoordSquare` is convex. -/
theorem convex_unitCoordSquare : Convex ℝ unitCoordSquare := by
  simpa only [unitCoordSquare_def] using convex_box 0 1 0 1

/-- `EuclideanGeometry.unitCoordSquare` is infinite. -/
theorem infinite_unitCoordSquare : unitCoordSquare.Infinite := by
  simpa only [unitCoordSquare_def] using infinite_box zero_lt_one zero_lt_one

/-- The axis-aligned rectangle $[0, d] \times [0, d^{-1}] \subseteq \mathbb{R}^2$ of unit area
for $d > 0$. -/
def unitRectangle (d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc 0 d ∧ p 1 ∈ Icc 0 d⁻¹}

/-- Definitional unfolding of `EuclideanGeometry.unitRectangle`. -/
theorem unitRectangle_def (d : ℝ) :
    unitRectangle d = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 0 d ∧ p 1 ∈ Icc 0 d⁻¹} := by
  rfl

/-- Membership characterization for `EuclideanGeometry.unitRectangle`. -/
@[simp, grind =]
theorem mem_unitRectangle_iff {d : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitRectangle d ↔ p 0 ∈ Icc 0 d ∧ p 1 ∈ Icc 0 d⁻¹ := by
  rfl

/-- At $d = 1$, `EuclideanGeometry.unitRectangle` equals `EuclideanGeometry.unitCoordSquare`. -/
@[simp, grind =]
theorem unitRectangle_one_eq_unitCoordSquare : unitRectangle 1 = unitCoordSquare := by
  simp [unitRectangle_def, unitCoordSquare_def]

/-- `EuclideanGeometry.unitRectangle` is closed. -/
theorem isClosed_unitRectangle (d : ℝ) : IsClosed (unitRectangle d) := by
  rw [unitRectangle_def]; exact isClosed_box 0 d 0 d⁻¹

/-- `EuclideanGeometry.unitRectangle` is compact. -/
theorem isCompact_unitRectangle (d : ℝ) : IsCompact (unitRectangle d) := by
  rw [unitRectangle_def]; exact isCompact_box 0 d 0 d⁻¹

/-- `EuclideanGeometry.unitRectangle` is convex. -/
theorem convex_unitRectangle (d : ℝ) : Convex ℝ (unitRectangle d) := by
  rw [unitRectangle_def]; exact convex_box 0 d 0 d⁻¹

/-- `EuclideanGeometry.unitRectangle` is Borel measurable. -/
theorem measurableSet_unitRectangle (d : ℝ) : MeasurableSet (unitRectangle d) :=
  (isClosed_unitRectangle d).measurableSet

/-- Exact planar Lebesgue measure of `EuclideanGeometry.unitRectangle` for $d > 0$. -/
theorem volume_unitRectangle {d : ℝ} (hd : 0 < d) : volume (unitRectangle d) = 1 := by
  rw [unitRectangle_def, volume_box, sub_zero, sub_zero, ← ENNReal.ofReal_mul hd.le,
    mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one]

/-- Real-valued planar Lebesgue measure of `EuclideanGeometry.unitRectangle` for $d > 0$. -/
theorem volumeReal_unitRectangle {d : ℝ} (hd : 0 < d) : volume.real (unitRectangle d) = 1 := by
  rw [measureReal_def, volume_unitRectangle hd, ENNReal.toReal_one]

/-- `EuclideanGeometry.unitRectangle` is infinite for $d > 0$. -/
theorem infinite_unitRectangle {d : ℝ} (hd : 0 < d) : (unitRectangle d).Infinite := by
  rw [unitRectangle_def]; exact infinite_box hd (inv_pos.mpr hd)

end PlanarBoxes

/-! ### Minimum $k$-Subset Convex Hull Area -/

section MinHullArea

/-- Minimum planar Lebesgue area $\mathrm{vol}(\mathrm{conv}(S))$ over $k$-element subsets
$S \subseteq P$, defaulting to $0$ when $k = 0$ or $|P| < k$. -/
noncomputable def minHullArea (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  if k = 0 ∨ P.card < k then 0
  else sInf ((fun S : Finset (EuclideanSpace ℝ (Fin 2)) ↦
    volume.real (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) ''
      (P.powersetCard k : Set (Finset (EuclideanSpace ℝ (Fin 2)))))

/-- Definitional unfolding of `EuclideanGeometry.minHullArea`. -/
theorem minHullArea_def (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    minHullArea k P =
      if k = 0 ∨ P.card < k then 0
      else sInf ((fun S : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        volume.real (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) ''
          (P.powersetCard k : Set (Finset (EuclideanSpace ℝ (Fin 2))))) := by
  rfl

/-- `EuclideanGeometry.minHullArea` is always nonnegative. -/
theorem minHullArea_nonneg (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ minHullArea k P := by
  rw [minHullArea_def]
  split_ifs
  · exact le_rfl
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨S, _, rfl⟩
    exact measureReal_nonneg

/-- For $k > 0$, `EuclideanGeometry.minHullArea` is at most the convex-hull area of any
$k$-element subset $S \subseteq P$. -/
theorem minHullArea_le_of_mem_powersetCard {k : ℕ}
    {P S : Finset (EuclideanSpace ℝ (Fin 2))} (hk : 0 < k) (hS : S ∈ P.powersetCard k) :
    minHullArea k P ≤ volume.real (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hkP : k ≤ P.card := hScard ▸ Finset.card_le_card hSP
  rw [minHullArea_def]
  split_ifs
  · omega
  · refine csInf_le ⟨0, ?_⟩ ⟨S, hS, rfl⟩
    rintro _ ⟨T, _, rfl⟩
    exact measureReal_nonneg

/-- For $0 < k \le |P|$, some $k$-element subset $S \subseteq P$ attains
`EuclideanGeometry.minHullArea` $k$ $P$. -/
theorem exists_mem_powersetCard_minHullArea_eq {k : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hk : 0 < k) (hkP : k ≤ P.card) :
    ∃ S ∈ P.powersetCard k,
      volume.real (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) = minHullArea k P := by
  let f : Finset E2 → ℝ := fun S ↦ volume.real (convexHull ℝ (S : Set E2))
  obtain ⟨S, hS, hmin⟩ :=
    Finset.exists_min_image (P.powersetCard k) f (Finset.powersetCard_nonempty.mpr hkP)
  refine ⟨S, hS, le_antisymm ?_ (minHullArea_le_of_mem_powersetCard hk hS)⟩
  rw [minHullArea_def]
  split_ifs
  · omega
  · refine le_csInf ⟨f S, ⟨S, hS, rfl⟩⟩ ?_
    rintro _ ⟨T, hT, rfl⟩
    exact hmin T hT

/-- Adding points to $P$ cannot increase `EuclideanGeometry.minHullArea` $k$ $P$ whenever
$0 < k \le |P_1|$. -/
theorem minHullArea_mono {k : ℕ} {P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hk : 0 < k) (hk1 : k ≤ P₁.card) (h12 : P₁ ⊆ P₂) :
    minHullArea k P₂ ≤ minHullArea k P₁ := by
  obtain ⟨S, hS, hSeq⟩ := exists_mem_powersetCard_minHullArea_eq hk hk1
  rw [← hSeq]
  exact minHullArea_le_of_mem_powersetCard hk (Finset.powersetCard_mono h12 hS)

/-- If $P$ lies in a finite-measure convex set $C$, then `minHullArea k P ≤ volume.real C`. -/
theorem minHullArea_le_volumeReal_of_subset_convex {k : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hCfin : volume C ≠ ⊤)
    (hPC : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C) :
    minHullArea k P ≤ volume.real C := by
  by_cases hcond : k = 0 ∨ P.card < k
  · rw [minHullArea_def]
    split_ifs
    exact measureReal_nonneg
  · have hk : 0 < k := by omega
    have hkP : k ≤ P.card := by omega
    obtain ⟨S, hS, hSeq⟩ := exists_mem_powersetCard_minHullArea_eq hk hkP
    have hSC : (S : Set E2) ⊆ C :=
      (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hS).1).trans hPC
    rw [← hSeq]
    exact ENNReal.toReal_mono hCfin (measure_mono (convexHull_min hSC hC))

private lemma volume_image_affineMap (f : E2 →ᵃ[ℝ] E2) (T : Set E2) :
    volume (f '' T) = ENNReal.ofReal |LinearMap.det f.linear| * volume T := by
  have hfx (x : E2) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  have himg : f '' T = (fun y ↦ y + f 0) '' (f.linear '' T) := by
    ext z
    simp only [mem_image]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨f.linear x, ⟨x, hx, rfl⟩, hfx x ▸ hxz⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hyz⟩ ↦ ⟨x, hx, (hfx x).symm ▸ hyz⟩⟩
  rw [himg, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap]

/-- A planar affine map scales the Lebesgue area of the convex hull of any set $S$ by
$|\det f_{\mathrm{lin}}|$. -/
theorem volumeReal_convexHull_image_affineMap (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ (f '' S)) =
      |LinearMap.det f.linear| * volume.real (convexHull ℝ S) := by
  rw [← AffineMap.image_convexHull, measureReal_def, measureReal_def, volume_image_affineMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- An injective planar affine map scales `EuclideanGeometry.minHullArea` by
$|\det f_{\mathrm{lin}}|$. -/
theorem minHullArea_image_affineMap (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (hf : Function.Injective f) :
    minHullArea k (P.image f) = |LinearMap.det f.linear| * minHullArea k P := by
  classical
  have hcard : (P.image f).card = P.card := Finset.card_image_of_injective P hf
  by_cases hcond : k = 0 ∨ P.card < k
  · have hcond' : k = 0 ∨ (P.image f).card < k := hcard ▸ hcond
    rw [minHullArea_def, minHullArea_def]
    split_ifs
    simp
  · have hk : 0 < k := by omega
    have hkP : k ≤ P.card := by omega
    have hkPf : k ≤ (P.image f).card := hcard ▸ hkP
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS, hSeq⟩ := exists_mem_powersetCard_minHullArea_eq hk hkP
      obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hSf : S.image f ∈ (P.image f).powersetCard k :=
        Finset.mem_powersetCard.mpr
          ⟨Finset.image_subset_image hSP, (Finset.card_image_of_injective S hf).trans hScard⟩
      calc
        minHullArea k (P.image f)
            ≤ volume.real (convexHull ℝ (↑(S.image f) : Set E2)) :=
          minHullArea_le_of_mem_powersetCard hk hSf
        _ = volume.real (convexHull ℝ (f '' (S : Set E2))) := by
          rw [Finset.coe_image]
        _ = |LinearMap.det f.linear| * minHullArea k P := by
          rw [volumeReal_convexHull_image_affineMap, hSeq]
    · obtain ⟨T, hT, hTeq⟩ := exists_mem_powersetCard_minHullArea_eq hk hkPf
      obtain ⟨hTPf, hTcard⟩ := Finset.mem_powersetCard.mp hT
      let S₀ : Finset E2 := P.filter (fun x ↦ f x ∈ T)
      have hS₀img : S₀.image f = T := by
        ext y
        simp only [S₀, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨_, ⟨_, hxT⟩, hy⟩ ↦ hy ▸ hxT, fun hy ↦ ?_⟩
        obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp (hTPf hy)
        exact ⟨x, ⟨hxP, hy⟩, rfl⟩
      have hS₀ : S₀ ∈ P.powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ P,
          by rw [← Finset.card_image_of_injective S₀ hf, hS₀img, hTcard]⟩
      calc
        |LinearMap.det f.linear| * minHullArea k P
            ≤ |LinearMap.det f.linear| * volume.real (convexHull ℝ (S₀ : Set E2)) :=
          mul_le_mul_of_nonneg_left (minHullArea_le_of_mem_powersetCard hk hS₀) (abs_nonneg _)
        _ = volume.real (convexHull ℝ (f '' (S₀ : Set E2))) :=
          (volumeReal_convexHull_image_affineMap _ f).symm
        _ = volume.real (convexHull ℝ (T : Set E2)) := by
          rw [← Finset.coe_image, hS₀img]
        _ = minHullArea k (P.image f) := hTeq

end MinHullArea

/-! ### Heilbronn Extremal Functions, Hierarchy, Monotonicity, and Scaling -/

section HeilbronnExtremals

/-- The Heilbronn extremal area $\Delta_k(C, n) = \sup_{|Q| = n,\, Q \subseteq C} \Delta_k(Q)$
for $n$-point subsets of $C \subseteq \mathbb{R}^2$. -/
noncomputable def heilbronnArea (C : Set (EuclideanSpace ℝ (Fin 2))) (k n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
    Q.card = n ∧ (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C ∧ y = minHullArea k Q}

/-- Definitional unfolding of `EuclideanGeometry.heilbronnArea`. -/
theorem heilbronnArea_def (C : Set (EuclideanSpace ℝ (Fin 2))) (k n : ℕ) :
    heilbronnArea C k n =
      sSup {y : ℝ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
        Q.card = n ∧ (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C ∧ y = minHullArea k Q} := by
  rfl

/-- `EuclideanGeometry.heilbronnArea` is always nonnegative. -/
theorem heilbronnArea_nonneg (C : Set (EuclideanSpace ℝ (Fin 2))) (k n : ℕ) :
    0 ≤ heilbronnArea C k n := by
  rw [heilbronnArea_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨Q, _, _, rfl⟩
  exact minHullArea_nonneg k Q

/-- The defining set of `EuclideanGeometry.heilbronnArea` is bounded above whenever $C$ is convex
with finite Lebesgue measure. -/
theorem bddAbove_heilbronnArea_of_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hCfin : volume C ≠ ⊤) (k n : ℕ) :
    BddAbove {y : ℝ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = n ∧ (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C ∧ y = minHullArea k Q} := by
  refine ⟨volume.real C, ?_⟩
  rintro _ ⟨Q, _, hQC, rfl⟩
  exact minHullArea_le_volumeReal_of_subset_convex hC hCfin hQC

/-- The defining set of `EuclideanGeometry.heilbronnArea` is nonempty whenever $C$ is infinite. -/
theorem nonempty_heilbronnArea_of_infinite {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hCinf : C.Infinite) (k n : ℕ) :
    {y : ℝ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = n ∧ (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C ∧ y = minHullArea k Q}.Nonempty := by
  obtain ⟨Q, hQC, hQcard⟩ := hCinf.exists_subset_card_eq n
  exact ⟨minHullArea k Q, Q, hQcard, hQC, rfl⟩

/-- For any finite-measure convex set $C$, `heilbronnArea C k n ≤ volume.real C`. -/
theorem heilbronnArea_le_volumeReal_of_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hCfin : volume C ≠ ⊤) (k n : ℕ) :
    heilbronnArea C k n ≤ volume.real C := by
  rw [heilbronnArea_def]
  refine Real.sSup_le ?_ measureReal_nonneg
  rintro _ ⟨Q, _, hQC, rfl⟩
  exact minHullArea_le_volumeReal_of_subset_convex hC hCfin hQC

/-- For any unit-area convex set $C$, `heilbronnArea C k n ≤ 1`. -/
theorem heilbronnArea_le_one {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hvol : volume.real C = 1) (k n : ℕ) :
    heilbronnArea C k n ≤ 1 := by
  have hCfin : volume C ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at hvol
  simpa [hvol] using heilbronnArea_le_volumeReal_of_convex hC hCfin k n

/-- Any $n$-point subset $Q$ of a finite-measure convex set $C$ satisfies
`minHullArea k Q ≤ heilbronnArea C k Q.card`. -/
theorem minHullArea_le_heilbronnArea {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hCfin : volume C ≠ ⊤) {k : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQC : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C) :
    minHullArea k Q ≤ heilbronnArea C k Q.card := by
  rw [heilbronnArea_def]
  exact le_csSup (bddAbove_heilbronnArea_of_convex hC hCfin k Q.card) ⟨Q, rfl, hQC, rfl⟩

/-- For any finite-measure convex set $C \subseteq \mathbb{R}^2$, `heilbronnArea C k n` is
monotone nonincreasing in $n$ for $0 < k \le m \le n$. -/
theorem heilbronnArea_mono {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCfin : volume C ≠ ⊤) {k m n : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hmn : m ≤ n) : heilbronnArea C k n ≤ heilbronnArea C k m := by
  rw [heilbronnArea_def]
  refine Real.sSup_le ?_ (heilbronnArea_nonneg C k m)
  rintro _ ⟨Q, rfl, hQC, rfl⟩
  obtain ⟨Q₀, hQ₀Q, hQ₀card⟩ := Finset.exists_subset_card_eq hmn
  have hQ₀C : (Q₀ : Set E2) ⊆ C := (Finset.coe_subset.mpr hQ₀Q).trans hQC
  calc
    minHullArea k Q ≤ minHullArea k Q₀ :=
      minHullArea_mono hk (hkm.trans hQ₀card.symm.le) hQ₀Q
    _ ≤ heilbronnArea C k Q₀.card := minHullArea_le_heilbronnArea hC hCfin hQ₀C
    _ = heilbronnArea C k m := by rw [hQ₀card]

/-- The Heilbronn extremal function on the unit square $[0, 1]^2$. -/
noncomputable def heilbronnSquare (k n : ℕ) : ℝ :=
  heilbronnArea unitCoordSquare k n

/-- Definitional unfolding of `EuclideanGeometry.heilbronnSquare`. -/
theorem heilbronnSquare_def (k n : ℕ) :
    heilbronnSquare k n = heilbronnArea unitCoordSquare k n := by
  rfl

/-- `EuclideanGeometry.heilbronnSquare` is always nonnegative. -/
theorem heilbronnSquare_nonneg (k n : ℕ) : 0 ≤ heilbronnSquare k n := by
  rw [heilbronnSquare_def]
  exact heilbronnArea_nonneg unitCoordSquare k n

/-- The defining set of `EuclideanGeometry.heilbronnSquare` is bounded above. -/
theorem bddAbove_heilbronnSquare (k n : ℕ) :
    BddAbove {y : ℝ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = n ∧ (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitCoordSquare ∧
        y = minHullArea k Q} :=
  bddAbove_heilbronnArea_of_convex convex_unitCoordSquare
    (by rw [volume_unitCoordSquare]; exact ENNReal.one_ne_top) k n

/-- The defining set of `EuclideanGeometry.heilbronnSquare` is nonempty. -/
theorem nonempty_heilbronnSquare (k n : ℕ) :
    {y : ℝ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = n ∧ (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitCoordSquare ∧
        y = minHullArea k Q}.Nonempty :=
  nonempty_heilbronnArea_of_infinite infinite_unitCoordSquare k n

/-- `EuclideanGeometry.heilbronnSquare` is at most $1$. -/
theorem heilbronnSquare_le_one (k n : ℕ) : heilbronnSquare k n ≤ 1 := by
  rw [heilbronnSquare_def]
  exact heilbronnArea_le_one convex_unitCoordSquare volume_real_unitCoordSquare k n

/-- Any $n$-point subset $Q \subseteq [0, 1]^2$ satisfies
`minHullArea k Q ≤ heilbronnSquare k Q.card`. -/
theorem minHullArea_le_heilbronnSquare {k : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQ : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitCoordSquare) :
    minHullArea k Q ≤ heilbronnSquare k Q.card := by
  rw [heilbronnSquare_def]
  exact minHullArea_le_heilbronnArea convex_unitCoordSquare
    (by rw [volume_unitCoordSquare]; exact ENNReal.one_ne_top) hQ

/-- The unit-square Heilbronn extremal function `heilbronnSquare k n` is monotone nonincreasing
in $n$ for $0 < k \le m \le n$. -/
theorem heilbronnSquare_mono {k m n : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hmn : m ≤ n) :
    heilbronnSquare k n ≤ heilbronnSquare k m := by
  rw [heilbronnSquare_def, heilbronnSquare_def]
  exact heilbronnArea_mono convex_unitCoordSquare
    (by rw [volume_unitCoordSquare]; exact ENNReal.one_ne_top) hk hkm hmn

/-- The Heilbronn extremal function over unit-area rectangles $[0, d] \times [0, d^{-1}]$ with
$0 < d \le 1$. -/
noncomputable def heilbronnRect (k n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ y = heilbronnArea (unitRectangle d) k n}

/-- Definitional unfolding of `EuclideanGeometry.heilbronnRect`. -/
theorem heilbronnRect_def (k n : ℕ) :
    heilbronnRect k n =
      sSup {y : ℝ | ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ y = heilbronnArea (unitRectangle d) k n} := by
  rfl

/-- `EuclideanGeometry.heilbronnRect` is always nonnegative. -/
theorem heilbronnRect_nonneg (k n : ℕ) : 0 ≤ heilbronnRect k n := by
  rw [heilbronnRect_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, rfl⟩
  exact heilbronnArea_nonneg _ k n

/-- The defining set of `EuclideanGeometry.heilbronnRect` is bounded above. -/
theorem bddAbove_heilbronnRect (k n : ℕ) :
    BddAbove {y : ℝ | ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ y = heilbronnArea (unitRectangle d) k n} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨d, hd0, _, rfl⟩
  exact heilbronnArea_le_one (convex_unitRectangle d) (volumeReal_unitRectangle hd0) k n

/-- The defining set of `EuclideanGeometry.heilbronnRect` is nonempty. -/
theorem nonempty_heilbronnRect (k n : ℕ) :
    {y : ℝ | ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ y = heilbronnArea (unitRectangle d) k n}.Nonempty :=
  ⟨heilbronnArea (unitRectangle 1) k n, 1, zero_lt_one, le_rfl, rfl⟩

/-- `EuclideanGeometry.heilbronnRect` is at most $1$. -/
theorem heilbronnRect_le_one (k n : ℕ) : heilbronnRect k n ≤ 1 := by
  rw [heilbronnRect_def]
  refine csSup_le (nonempty_heilbronnRect k n) ?_
  rintro _ ⟨d, hd0, _, rfl⟩
  exact heilbronnArea_le_one (convex_unitRectangle d) (volumeReal_unitRectangle hd0) k n

/-- Any $n$-point subset $Q \subseteq [0, d] \times [0, d^{-1}]$ with $0 < d \le 1$ satisfies
`minHullArea k Q ≤ heilbronnRect k Q.card`. -/
theorem minHullArea_le_heilbronnRect {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {k : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQ : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitRectangle d) :
    minHullArea k Q ≤ heilbronnRect k Q.card := by
  have h1 : minHullArea k Q ≤ heilbronnArea (unitRectangle d) k Q.card :=
    minHullArea_le_heilbronnArea (convex_unitRectangle d)
      (by rw [volume_unitRectangle hd0]; exact ENNReal.one_ne_top) hQ
  rw [heilbronnRect_def]
  exact h1.trans (le_csSup (bddAbove_heilbronnRect k Q.card) ⟨d, hd0, hd1, rfl⟩)

/-- The unit-rectangle Heilbronn extremal function `heilbronnRect k n` is monotone nonincreasing
in $n$ for $0 < k \le m \le n$. -/
theorem heilbronnRect_mono {k m n : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hmn : m ≤ n) :
    heilbronnRect k n ≤ heilbronnRect k m := by
  rw [heilbronnRect_def]
  refine Real.sSup_le ?_ (heilbronnRect_nonneg k m)
  rintro _ ⟨d, hd0, hd1, rfl⟩
  have hCfin : volume (unitRectangle d) ≠ ⊤ := by
    rw [volume_unitRectangle hd0]
    exact ENNReal.one_ne_top
  calc
    heilbronnArea (unitRectangle d) k n ≤ heilbronnArea (unitRectangle d) k m :=
      heilbronnArea_mono (convex_unitRectangle d) hCfin hk hkm hmn
    _ ≤ heilbronnRect k m := by
      rw [heilbronnRect_def]
      exact le_csSup (bddAbove_heilbronnRect k m) ⟨d, hd0, hd1, rfl⟩

/-- The Heilbronn extremal function over unit-area planar convex sets $C \subseteq \mathbb{R}^2$. -/
noncomputable def heilbronnConvex (k n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ C ∧ volume.real C = 1 ∧ y = heilbronnArea C k n}

/-- Definitional unfolding of `EuclideanGeometry.heilbronnConvex`. -/
theorem heilbronnConvex_def (k n : ℕ) :
    heilbronnConvex k n =
      sSup {y : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
        Convex ℝ C ∧ volume.real C = 1 ∧ y = heilbronnArea C k n} := by
  rfl

/-- `EuclideanGeometry.heilbronnConvex` is always nonnegative. -/
theorem heilbronnConvex_nonneg (k n : ℕ) : 0 ≤ heilbronnConvex k n := by
  rw [heilbronnConvex_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, rfl⟩
  exact heilbronnArea_nonneg _ k n

/-- The defining set of `EuclideanGeometry.heilbronnConvex` is bounded above. -/
theorem bddAbove_heilbronnConvex (k n : ℕ) :
    BddAbove {y : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧ volume.real C = 1 ∧ y = heilbronnArea C k n} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨C, hC, hvol, rfl⟩
  exact heilbronnArea_le_one hC hvol k n

/-- The defining set of `EuclideanGeometry.heilbronnConvex` is nonempty. -/
theorem nonempty_heilbronnConvex (k n : ℕ) :
    {y : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧ volume.real C = 1 ∧ y = heilbronnArea C k n}.Nonempty :=
  ⟨heilbronnArea unitCoordSquare k n, unitCoordSquare, convex_unitCoordSquare,
    volume_real_unitCoordSquare, rfl⟩

/-- `EuclideanGeometry.heilbronnConvex` is at most $1$. -/
theorem heilbronnConvex_le_one (k n : ℕ) : heilbronnConvex k n ≤ 1 := by
  rw [heilbronnConvex_def]
  refine csSup_le (nonempty_heilbronnConvex k n) ?_
  rintro _ ⟨C, hC, hvol, rfl⟩
  exact heilbronnArea_le_one hC hvol k n

/-- Any unit-area convex set $C$ satisfies `heilbronnArea C k n ≤ heilbronnConvex k n`. -/
theorem heilbronnArea_le_heilbronnConvex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hvol : volume.real C = 1) (k n : ℕ) :
    heilbronnArea C k n ≤ heilbronnConvex k n := by
  rw [heilbronnConvex_def]
  exact le_csSup (bddAbove_heilbronnConvex k n) ⟨C, hC, hvol, rfl⟩

/-- The universal unit-convex Heilbronn extremal function `heilbronnConvex k n` is monotone
nonincreasing in $n$ for $0 < k \le m \le n$. -/
theorem heilbronnConvex_mono {k m n : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hmn : m ≤ n) :
    heilbronnConvex k n ≤ heilbronnConvex k m := by
  rw [heilbronnConvex_def]
  refine Real.sSup_le ?_ (heilbronnConvex_nonneg k m)
  rintro _ ⟨C, hC, hvol, rfl⟩
  have hCfin : volume C ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at hvol
  calc
    heilbronnArea C k n ≤ heilbronnArea C k m :=
      heilbronnArea_mono hC hCfin hk hkm hmn
    _ ≤ heilbronnConvex k m := heilbronnArea_le_heilbronnConvex hC hvol k m

/-- Monotonicity from the unit square to unit-area rectangles:
`heilbronnSquare k n ≤ heilbronnRect k n`. -/
theorem heilbronnSquare_le_heilbronnRect (k n : ℕ) :
    heilbronnSquare k n ≤ heilbronnRect k n := by
  rw [heilbronnSquare_def, ← unitRectangle_one_eq_unitCoordSquare, heilbronnRect_def]
  exact le_csSup (bddAbove_heilbronnRect k n) ⟨1, zero_lt_one, le_rfl, rfl⟩

/-- Monotonicity from unit-area rectangles to general unit-area convex sets:
`heilbronnRect k n ≤ heilbronnConvex k n`. -/
theorem heilbronnRect_le_heilbronnConvex (k n : ℕ) :
    heilbronnRect k n ≤ heilbronnConvex k n := by
  rw [heilbronnRect_def]
  refine csSup_le (nonempty_heilbronnRect k n) ?_
  rintro _ ⟨d, hd0, _, rfl⟩
  exact heilbronnArea_le_heilbronnConvex (convex_unitRectangle d)
    (volumeReal_unitRectangle hd0) k n

private def planarLin (a b c d : ℝ) : E2 →ₗ[ℝ] E2 where
  toFun p := planarPoint (a * p 0 + b * p 1) (c * p 0 + d * p 1)
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring

private lemma planarLin_apply (a b c d : ℝ) (p : E2) :
    planarLin a b c d p = planarPoint (a * p 0 + b * p 1) (c * p 0 + d * p 1) :=
  rfl

private lemma det_planarLin (a b c d : ℝ) :
    LinearMap.det (planarLin a b c d) = a * d - b * c := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planarLin_apply, EuclideanSpace.basisFun_toBasis]

private lemma heilbronnArea_subset_le_of_affineMap
    {C D : Set E2} (hD : Convex ℝ D) (hDfin : volume D ≠ ⊤)
    (f : E2 →ᵃ[ℝ] E2) (hf : Function.Injective f) (hfCD : f '' C ⊆ D)
    {c : ℝ} (hc : 0 < c) (hdet : |LinearMap.det f.linear| = c⁻¹) (k n : ℕ) :
    heilbronnArea C k n ≤ c * heilbronnArea D k n := by
  rw [heilbronnArea_def]
  refine Real.sSup_le ?_ (mul_nonneg hc.le (heilbronnArea_nonneg D k n))
  rintro _ ⟨Q, rfl, hQC, rfl⟩
  have hQD : ((Q.image f : Finset E2) : Set E2) ⊆ D := by
    rw [Finset.coe_image]
    exact (image_mono hQC).trans hfCD
  have hcard : (Q.image f).card = Q.card := Finset.card_image_of_injective Q hf
  have himg : minHullArea k (Q.image f) = c⁻¹ * minHullArea k Q := by
    rw [minHullArea_image_affineMap k Q f hf, hdet]
  have hQ_eq : minHullArea k Q = c * minHullArea k (Q.image f) := by
    rw [himg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hQ_eq]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  simpa [hcard] using minHullArea_le_heilbronnArea hD hDfin hQD

/-- Rescaling a convex set $C \subseteq \mathbb{R}^2$ of finite positive area $A$ to unit area
gives $\Delta_k(C, n) \le A\,\Delta''_k(n)$. -/
theorem heilbronnArea_le_mul_heilbronnConvex
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCpos : 0 < volume.real C) (hCfin : volume C ≠ ⊤) (k n : ℕ) :
    heilbronnArea C k n ≤ volume.real C * heilbronnConvex k n := by
  let A : ℝ := volume.real C
  let s : ℝ := (Real.sqrt A)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hCpos)
  have hs_sq : s ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hCpos.le]
  let f : E2 →ᵃ[ℝ] E2 := (planarLin s 0 0 s).toAffineMap
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have h0 := congrArg (fun x : E2 ↦ x 0) hpq
    have h1 := congrArg (fun x : E2 ↦ x 1) hpq
    simp only [f, LinearMap.coe_toAffineMap, planarLin_apply, planarPoint_apply_zero,
      planarPoint_apply_one, zero_mul, add_zero, zero_add] at h0 h1
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hs_pos.ne' h0
    · exact mul_left_cancel₀ hs_pos.ne' h1
  have hdet : |LinearMap.det f.linear| = A⁻¹ := by
    change |LinearMap.det (planarLin s 0 0 s)| = A⁻¹
    rw [det_planarLin, mul_zero, sub_zero, ← sq, hs_sq, abs_of_pos (inv_pos.mpr hCpos)]
  have hC'_conv : Convex ℝ (f '' C) := hC.affine_image f
  have hC'_fin : volume (f '' C) ≠ ⊤ := by
    rw [volume_image_affineMap]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCfin
  have hC'_vol : volume.real (f '' C) = 1 := by
    rw [measureReal_def, volume_image_affineMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, hdet]
    exact inv_mul_cancel₀ hCpos.ne'
  have h1 := heilbronnArea_subset_le_of_affineMap hC'_conv hC'_fin f hf_inj Subset.rfl hCpos
    hdet k n
  exact h1.trans (mul_le_mul_of_nonneg_left
    (heilbronnArea_le_heilbronnConvex hC'_conv hC'_vol k n) hCpos.le)

private lemma heilbronnArea_box_le_of_le {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hwh : b₁ - a₁ ≤ b₂ - a₂) (k n : ℕ) :
    heilbronnArea {p : E2 | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} k n ≤
      (b₁ - a₁) * (b₂ - a₂) * heilbronnRect k n := by
  let w : ℝ := b₁ - a₁
  let h : ℝ := b₂ - a₂
  have hw : 0 < w := sub_pos.mpr hab₁
  have hh : 0 < h := sub_pos.mpr hab₂
  let A : ℝ := w * h
  have hA : 0 < A := mul_pos hw hh
  let s : ℝ := (Real.sqrt A)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hA)
  have hs_sq : s ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
  let d : ℝ := Real.sqrt (w / h)
  have hd0 : 0 < d := Real.sqrt_pos.mpr (div_pos hw hh)
  have hd1 : d ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hh).mpr hwh)
  have hsw : s * w = d := by
    rw [← Real.sqrt_sq (mul_pos hs_pos hw).le, mul_pow, hs_sq]
    congr 1; dsimp [A]; field_simp [hw.ne', hh.ne']
  have hsh : s * h = d⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_sq (mul_pos hs_pos hh).le, mul_pow, hs_sq]
    congr 1; dsimp [A]; field_simp [hw.ne', hh.ne']
  let f : E2 →ᵃ[ℝ] E2 :=
    { toFun := fun p ↦ planarPoint (s * (p 0 - a₁)) (s * (p 1 - a₂))
      linear := planarLin s 0 0 s
      map_vadd' := fun v p ↦ by
        ext i; fin_cases i <;> simp [planarLin_apply, vadd_eq_add] <;> ring }
  have hf_inj : Function.Injective f := by
    intro p q hpq
    simp only [f, AffineMap.coe_mk, planarPoint_inj] at hpq
    ext i; fin_cases i
    · exact sub_left_injective (mul_left_cancel₀ hs_pos.ne' hpq.1)
    · exact sub_left_injective (mul_left_cancel₀ hs_pos.ne' hpq.2)
  have hf_sub : f '' {p : E2 | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} ⊆ unitRectangle d := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_unitRectangle_iff]
    simp only [f, AffineMap.coe_mk, planarPoint_apply_zero, planarPoint_apply_one, mem_Icc]
    refine ⟨⟨mul_nonneg hs_pos.le (sub_nonneg.mpr hp.1.1), ?_⟩,
      ⟨mul_nonneg hs_pos.le (sub_nonneg.mpr hp.2.1), ?_⟩⟩
    · rw [← hsw]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hp.1.2 a₁) hs_pos.le
    · rw [← hsh]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2.2 a₂) hs_pos.le
  have hdet : |LinearMap.det f.linear| = A⁻¹ := by
    change |LinearMap.det (planarLin s 0 0 s)| = A⁻¹
    rw [det_planarLin, mul_zero, sub_zero, ← sq, hs_sq, abs_of_pos (inv_pos.mpr hA)]
  have hDfin : volume (unitRectangle d) ≠ ⊤ := by
    rw [volume_unitRectangle hd0]; exact ENNReal.one_ne_top
  have h1 := heilbronnArea_subset_le_of_affineMap (convex_unitRectangle d) hDfin
    f hf_inj hf_sub hA hdet k n
  rw [heilbronnRect_def]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_heilbronnRect k n) ⟨d, hd0, hd1, rfl⟩) hA.le)

/-- Rescaling an axis-aligned closed rectangle $[a_1, b_1] \times [a_2, b_2]$ of positive area
$A = (b_1 - a_1)(b_2 - a_2)$ to a unit-area rectangle $[0, d] \times [0, d^{-1}]$ with
$d \in (0, 1]$ gives $\Delta_k([a_1, b_1] \times [a_2, b_2], n) \le A\,\Delta'_k(n)$. -/
theorem heilbronnArea_box_le_mul_heilbronnRect {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (k n : ℕ) :
    heilbronnArea {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂} k n ≤
      (b₁ - a₁) * (b₂ - a₂) * heilbronnRect k n := by
  rcases le_or_gt (b₁ - a₁) (b₂ - a₂) with hwh | hhw
  · exact heilbronnArea_box_le_of_le hab₁ hab₂ hwh k n
  · let Box₁ : Set E2 := {p : E2 | p 0 ∈ Icc a₁ b₁ ∧ p 1 ∈ Icc a₂ b₂}
    let Box₂ : Set E2 := {p : E2 | p 0 ∈ Icc a₂ b₂ ∧ p 1 ∈ Icc a₁ b₁}
    let f : E2 →ᵃ[ℝ] E2 := (planarLin 0 1 1 0).toAffineMap
    have hf_inj : Function.Injective f := by
      intro p q hpq
      have h0 := congrArg (fun x : E2 ↦ x 0) hpq
      have h1 := congrArg (fun x : E2 ↦ x 1) hpq
      simp only [f, LinearMap.coe_toAffineMap, planarLin_apply, planarPoint_apply_zero,
        planarPoint_apply_one, zero_mul, one_mul, zero_add, add_zero] at h0 h1
      ext i; fin_cases i <;> assumption
    have hf_sub : f '' Box₁ ⊆ Box₂ := by
      rintro _ ⟨p, hp, rfl⟩
      simp only [Box₂, mem_ofPred_eq, f, LinearMap.coe_toAffineMap, planarLin_apply,
        planarPoint_apply_zero, planarPoint_apply_one, zero_mul, one_mul, zero_add, add_zero]
      exact ⟨hp.2, hp.1⟩
    have hdet : |LinearMap.det f.linear| = (1 : ℝ)⁻¹ := by
      change |LinearMap.det (planarLin 0 1 1 0)| = (1 : ℝ)⁻¹
      rw [det_planarLin]; norm_num
    have hBox₂_conv : Convex ℝ Box₂ := fun p hp q hq u v hu hv huv ↦
      ⟨convex_Icc _ _ hp.1 hq.1 hu hv huv, convex_Icc _ _ hp.2 hq.2 hu hv huv⟩
    have hBox₂_fin : volume Box₂ ≠ ⊤ := by
      dsimp [Box₂]; rw [volume_box]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 := heilbronnArea_subset_le_of_affineMap hBox₂_conv hBox₂_fin
      f hf_inj hf_sub zero_lt_one hdet k n
    rw [one_mul] at h1
    have h2 := heilbronnArea_box_le_of_le hab₂ hab₁ hhw.le k n
    rw [mul_comm (b₂ - a₂) (b₁ - a₁)] at h2
    exact h1.trans h2

end HeilbronnExtremals

end EuclideanGeometry

/-! ### Regularity of Positive-Area Planar Convex Sets -/

namespace Convex

open EuclideanGeometry MeasureTheory Metric Set

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma interior_nonempty_of_volumeReal_pos {C : Set E2}
    (hC : Convex ℝ C) (hpos : 0 < volume.real C) : (interior C).Nonempty := by
  have hne0 : volume C ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hpos
  rw [hC.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hspan
  exact hne0 (measure_mono_null (subset_affineSpan ℝ C)
    (Measure.addHaar_affineSubspace volume (affineSpan ℝ C) hspan))

/-- Any convex set $C \subseteq \mathbb{R}^2$ with positive real Lebesgue measure is
null-measurable. -/
theorem nullMeasurableSet_of_volumeReal_pos {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (_hpos : 0 < volume.real C) : NullMeasurableSet C volume :=
  nullMeasurableSet_of_null_frontier (hC.addHaar_frontier volume)

/-- Any convex set $C \subseteq \mathbb{R}^2$ with positive real Lebesgue measure is infinite. -/
theorem infinite_of_volumeReal_pos {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hpos : 0 < volume.real C) : C.Infinite := by
  obtain ⟨x, hx⟩ := interior_nonempty_of_volumeReal_pos hC hpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hunit : ‖planarPoint 1 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hinj : Function.Injective (fun t : ℝ ↦ x + t • planarPoint 1 0) := by
    intro t₁ t₂ ht
    have h1 := congrArg (fun p : E2 ↦ p 0) ht
    simpa using h1
  refine ((Ioo_infinite (neg_lt_self hr)).image hinj.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine hball ?_
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hunit, mul_one, Real.norm_eq_abs]
  exact abs_lt.mpr ht

private noncomputable def planarParallelogramMap (x₀ w u : E2) : E2 →ᵃ[ℝ] E2 where
  toFun p := x₀ + (p 0 • w + p 1 • u)
  linear :=
    { toFun := fun p ↦ p 0 • w + p 1 • u
      map_add' := fun p q ↦ by ext i; simp; ring
      map_smul' := fun c p ↦ by ext i; simp [smul_add, smul_smul] }
  map_vadd' p q := by ext i; simp; ring

private lemma det_planarParallelogramMap (x₀ w u : E2) :
    LinearMap.det (planarParallelogramMap x₀ w u).linear = w 0 * u 1 - u 0 * w 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planarParallelogramMap, EuclideanSpace.basisFun_toBasis]

private lemma volume_image_affineMap_aux (f : E2 →ᵃ[ℝ] E2) (T : Set E2) :
    volume (f '' T) = ENNReal.ofReal |LinearMap.det f.linear| * volume T := by
  have hfx (x : E2) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  have himg : f '' T = (fun y ↦ y + f 0) '' (f.linear '' T) := by
    ext z
    simp only [mem_image]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨f.linear x, ⟨x, hx, rfl⟩, hfx x ▸ hxz⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hyz⟩ ↦ ⟨x, hx, (hfx x).symm ▸ hyz⟩⟩
  rw [himg, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap]

/-- Any convex set $C \subseteq \mathbb{R}^2$ with positive real Lebesgue measure is bounded. -/
theorem isBounded_of_volumeReal_pos {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hpos : 0 < volume.real C) : Bornology.IsBounded C := by
  have hCfin : volume C ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at hpos
  obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_volumeReal_pos hC hpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  by_contra hnb
  rw [Metric.isBounded_iff_subset_closedBall x₀] at hnb
  push Not at hnb
  have hnot := hnb ((8 / r) * volume.real C)
  rw [not_subset] at hnot
  obtain ⟨y, hyC, hyR⟩ := hnot
  simp only [mem_closedBall, not_le] at hyR
  let w : E2 := y - x₀
  have hw_pos : 0 < ‖w‖ := by
    have hnn : 0 ≤ (8 / r) * volume.real C := by positivity
    rw [dist_eq_norm] at hyR
    exact hnn.trans_lt hyR
  let u : E2 := ((r / 2) / ‖w‖) • planarPoint (-w 1) (w 0)
  have hrot_norm : ‖planarPoint (-w 1) (w 0)‖ = ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [planarPoint_apply_zero, planarPoint_apply_one, Real.norm_eq_abs, sq_abs]
    ring_nf
  have hzu : x₀ + u ∈ C := by
    refine hball ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hrot_norm, Real.norm_of_nonneg
      (by positivity), div_mul_cancel₀ _ hw_pos.ne']
    linarith
  let Q : Set E2 := {p | p 0 ∈ Icc 0 (1 / 2) ∧ p 1 ∈ Icc 0 (1 / 2)}
  have hsub : planarParallelogramMap x₀ w u '' Q ⊆ C := by
    rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
    have hp_eq : planarParallelogramMap x₀ w u p =
        (1 / 2 : ℝ) • ((1 - 2 * p 0) • x₀ + (2 * p 0) • y) +
        (1 / 2 : ℝ) • ((1 - 2 * p 1) • x₀ + (2 * p 1) • (x₀ + u)) := by
      simp only [planarParallelogramMap, AffineMap.coe_mk, w]
      module
    rw [hp_eq]
    have hseg1 : (1 - 2 * p 0) • x₀ + (2 * p 0) • y ∈ C :=
      hC (interior_subset hx₀) hyC (by linarith [hp0.2]) (by linarith [hp0.1]) (by ring)
    have hseg2 : (1 - 2 * p 1) • x₀ + (2 * p 1) • (x₀ + u) ∈ C :=
      hC (interior_subset hx₀) hzu (by linarith [hp1.2]) (by linarith [hp1.1]) (by ring)
    exact hC hseg1 hseg2 (by norm_num) (by norm_num) (by norm_num)
  have hw_sq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs]
  have hdet : LinearMap.det (planarParallelogramMap x₀ w u).linear = (r / 2) * ‖w‖ := by
    rw [det_planarParallelogramMap]
    simp only [u, PiLp.smul_apply, smul_eq_mul, planarPoint_apply_zero, planarPoint_apply_one]
    calc
      w 0 * ((r / 2) / ‖w‖ * w 0) - (r / 2) / ‖w‖ * -w 1 * w 1
          = ((r / 2) / ‖w‖) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = ((r / 2) / ‖w‖) * ‖w‖ ^ 2 := by rw [← hw_sq]
      _ = (r / 2) * ‖w‖ := by field_simp [hw_pos.ne']
  have hvolQ : volume.real Q = 1 / 4 := by
    rw [volumeReal_box (by norm_num) (by norm_num)]
    norm_num
  have hvol_img : volume.real (planarParallelogramMap x₀ w u '' Q) = (r / 8) * ‖w‖ := by
    rw [measureReal_def, volume_image_affineMap_aux, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, hvolQ, hdet,
      abs_of_pos (by positivity)]
    ring
  have hle : (r / 8) * ‖w‖ ≤ volume.real C := by
    rw [← hvol_img]
    exact ENNReal.toReal_mono hCfin (measure_mono hsub)
  have hlt : volume.real C < (r / 8) * ‖w‖ := by
    rw [dist_eq_norm] at hyR
    calc
      volume.real C = (r / 8) * ((8 / r) * volume.real C) := by field_simp [hr.ne']
      _ < (r / 8) * ‖w‖ := mul_lt_mul_of_pos_left hyR (by positivity)
  linarith

end Convex
