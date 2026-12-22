module

public import PaperLib.Geometry.Metric.MedianCubeCompletion.Gate
public import PaperLib.Geometry.Metric.ReshetnyakGluing.Gluing

/-!
# Median Cube Completion: $\mathrm{CAT}(0)$ Geometry and Properness

This module establishes the piecewise-Euclidean $\mathrm{CAT}(0)$ geometry and properness of median
cube realizations `PaperLib.CubicalComplex.MedianCubeSpace V` over an arbitrary coordinate index
type `H : Type u` (living in `Type 0` whenever `H : Type`), proved under standard Lean axioms via
Reshetnyak's gluing theorem and hyperplane decomposition:

- **$\mathrm{CAT}(0)$ retract convexity and metric-gluing transfers**
  (`PaperLib.Metric.isGeodesicallyConvex_range_of_retract`,
  `PaperLib.Metric.isCATZeroSpace_of_isometryEquiv`, `PaperLib.Metric.MetricGlue.compactSpace`,
  `PaperLib.Metric.MetricGlue.dist_lift_le`): geodesic convexity of $1$-Lipschitz retracts in
  $\mathrm{CAT}(0)$ spaces, $\mathrm{CAT}(0)$ invariance under `IsometryEquiv`, and compactness and
  $1$-Lipschitz lifting on `PaperLib.Metric.MetricGlue`.
- **Finite hyperplane induction and Reshetnyak double gluing**
  (`PaperLib.CubicalComplex.MedianCubeSpace.compactSpace_of_finite`,
  `PaperLib.CubicalComplex.MedianCubeSpace.isCATZeroSpace_of_finite`): induction on the number of
  active hyperplanes, splitting a finite median cube set $C$ along an active hyperplane $h$ into
  $C_0 \cup_{A \times \{0\}} (A \times [0, 1]) \cup_{A \times \{1\}} C_1$.
- **Global $\mathrm{CAT}(0)$ theorem for arbitrary median cube sets**
  (`PaperLib.CubicalComplex.MedianCubeSpace.instIsGeodesicSpace`,
  `PaperLib.CubicalComplex.MedianCubeSpace.instIsCATZeroSpace`): every median cube realization
  (finite or infinite) is a $\mathrm{CAT}(0)$ metric space, proved by embedding any finite point
  configuration isometrically into a finite hyperplane convex hull.
- **Local finiteness and properness** (`PaperLib.CubicalComplex.IsLocallyFiniteCubeSet`,
  `PaperLib.CubicalComplex.MedianCubeSpace.round`,
  `PaperLib.CubicalComplex.MedianCubeSpace.starVerts`,
  `PaperLib.CubicalComplex.MedianCubeSpace.exists_finite_hull_covering_closedBall`,
  `PaperLib.CubicalComplex.MedianCubeSpace.instProperSpace`): finite vertex degrees imply every
  closed ball lies inside a finite convex hull, yielding `ProperSpace (MedianCubeSpace V)`.

## Main declarations

- `PaperLib.Metric.isGeodesicallyConvex_range_of_retract`,
  `PaperLib.Metric.isCATZeroSpace_of_isometryEquiv`, `PaperLib.Metric.MetricGlue.compactSpace`,
  `PaperLib.Metric.MetricGlue.dist_lift_le`.
- `PaperLib.CubicalComplex.MedianCubeSpace.compactSpace_of_finite`,
  `PaperLib.CubicalComplex.MedianCubeSpace.isCATZeroSpace_of_finite`,
  `PaperLib.CubicalComplex.MedianCubeSpace.instIsGeodesicSpace`,
  `PaperLib.CubicalComplex.MedianCubeSpace.instIsCATZeroSpace`.
- `PaperLib.CubicalComplex.IsLocallyFiniteCubeSet`,
  `PaperLib.CubicalComplex.MedianCubeSpace.round`,
  `PaperLib.CubicalComplex.MedianCubeSpace.starVerts`,
  `PaperLib.CubicalComplex.MedianCubeSpace.exists_finite_hull_covering_closedBall`,
  `PaperLib.CubicalComplex.MedianCubeSpace.instProperSpace`.
- Positive and negative witnesses: `PaperLib.CubicalComplex.isMedianCubeSet_univ_fin_two`,
  `PaperLib.CubicalComplex.not_isMedianCubeSet_antipodal_fin_two`,
  `PaperLib.CubicalComplex.isMedianCubeSet_and_not_locallyFinite_finiteSupport_nat`.

## References

- V. Chepoi, *Graphs of Some CAT(0) Complexes*, Adv. Appl. Math. 24 (2000), 125–179.
- M. Sageev, *Ends of Group Pairs and Non-Positively Curved Cube Complexes*, Proc. London Math.
  Soc. (3) 71 (1995), 585–617.
- G. A. Niblo and L. D. Reeves, *The geometry of cube complexes and the complexity of their
  fundamental groups*, Topology 37 (1998), 621–633.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001.
-/

public section

open Filter Set Topology
open scoped PaperLib.Metric PaperLib.WithLp

/-! ### Retract convexity, metric-gluing helpers, and $\mathrm{CAT}(0)$ transfers -/

namespace PaperLib.Metric

open _root_.Metric (IsGeodesicallyConvex isGeodesicallyConvex_iff)

/-- In any $\mathrm{CAT}(0)$ metric space `X`, the range of an isometric embedding `i : A → X`
admitting a $1$-Lipschitz left inverse `r : X → A` is geodesically convex. -/
theorem isGeodesicallyConvex_range_of_retract {X A : Type*} [MetricSpace X] [PseudoMetricSpace A]
    [TauCeti.IsCATZeroSpace X] {i : A → X} {r : X → A}
    (hi : Isometry i) (hri : ∀ a : A, r (i a) = a)
    (hr : ∀ x y : X, dist (r x) (r y) ≤ dist x y) :
    IsGeodesicallyConvex (Set.range i) := by
  rw [isGeodesicallyConvex_iff]
  rintro γ _ _ hγ ⟨a, rfl⟩ ⟨b, rfl⟩ t ht
  let c : A := r (γ t)
  have hca : dist (i c) (i a) ≤ t * dist (i a) (i b) := by
    calc dist (i c) (i a) = dist (r (γ t)) (r (i a)) := by rw [hri a, hi.dist_eq]
      _ ≤ dist (γ t) (i a) := hr (γ t) (i a)
      _ = t * dist (i a) (i b) := by rw [dist_comm, hγ.dist_source_apply ht]
  have hcb : dist (i c) (i b) ≤ (1 - t) * dist (i a) (i b) := by
    calc dist (i c) (i b) = dist (r (γ t)) (r (i b)) := by rw [hri b, hi.dist_eq]
      _ ≤ dist (γ t) (i b) := hr (γ t) (i b)
      _ = (1 - t) * dist (i a) (i b) := hγ.dist_apply_target ht
  have hcn := hγ.dist_sq_le (i c) ht
  have h1 := pow_le_pow_left₀ dist_nonneg hca 2
  have h2 := pow_le_pow_left₀ dist_nonneg hcb 2
  have h0 : dist (i c) (γ t) ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left h2 ht.1]
  exact ⟨c, dist_eq_zero.1 (le_antisymm (by nlinarith [sq_nonneg (dist (i c) (γ t))]) dist_nonneg)⟩

/-- Transfer `TauCeti.IsCATZeroSpace` forward along an `IsometryEquiv`. -/
theorem isCATZeroSpace_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [TauCeti.IsCATZeroSpace X] (e : X ≃ᵢ Y) : TauCeti.IsCATZeroSpace Y := by
  have : TauCeti.IsGeodesicSpace Y := ⟨fun y₁ y₂ ↦ by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (e.symm y₁) (e.symm y₂)
    exact ⟨e ∘ γ, by simpa only [IsometryEquiv.apply_symm_apply] using hγ.comp_isometry e.isometry⟩⟩
  exact TauCeti.IsCATZeroSpace.of_isometry e.symm.isometry

namespace MetricGlue

universe u v w

/-- Gluing two compact metric spaces along a nonempty seam yields a compact space. -/
theorem compactSpace {X₁ : Type u} {X₂ : Type v} {A : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [MetricSpace A]
    [CompactSpace X₁] [CompactSpace X₂] [Nonempty A]
    {i₁ : A → X₁} {i₂ : A → X₂} (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    CompactSpace (MetricGlue hi₁ hi₂) := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (MetricGlue hi₁ hi₂)) =
      (inl hi₁ hi₂ '' Set.univ) ∪ (inr hi₁ hi₂ '' Set.univ) := by
    ext p; simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
    induction p using ind with
    | hl x => exact Or.inl ⟨x, rfl⟩
    | hr y => exact Or.inr ⟨y, rfl⟩
  rw [huniv]
  exact (isCompact_univ.image
    (PaperLib.Metric.MetricGlue.isometry_inl hi₁ hi₂).continuous).union
    (isCompact_univ.image (PaperLib.Metric.MetricGlue.isometry_inr hi₁ hi₂).continuous)

/-- A map out of `PaperLib.Metric.MetricGlue hi₁ hi₂` that is $1$-Lipschitz on both glued pieces
is globally $1$-Lipschitz. -/
theorem dist_lift_le {X₁ : Type u} {X₂ : Type v} {A : Type w} {Y : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace A] [PseudoMetricSpace Y]
    [Nonempty A] {i₁ : A → X₁} {i₂ : A → X₂} (hi₁ : Isometry i₁) (hi₂ : Isometry i₂)
    {fl : X₁ → Y} {fr : X₂ → Y} (hgl : ∀ a : A, fl (i₁ a) = fr (i₂ a))
    (hfl : ∀ x x' : X₁, dist (fl x) (fl x') ≤ dist x x')
    (hfr : ∀ y y' : X₂, dist (fr y) (fr y') ≤ dist y y')
    (p q : MetricGlue hi₁ hi₂) :
    dist (lift hi₁ hi₂ fl fr hgl p) (lift hi₁ hi₂ fl fr hgl q) ≤ dist p q := by
  have hcross (x : X₁) (y : X₂) : dist (fl x) (fr y) ≤ seamDist i₁ i₂ x y :=
    le_seamDist fun a ↦ by
      calc dist (fl x) (fr y)
          ≤ dist (fl x) (fl (i₁ a)) + dist (fl (i₁ a)) (fr y) := dist_triangle _ _ _
        _ = dist (fl x) (fl (i₁ a)) + dist (fr (i₂ a)) (fr y) := by rw [hgl a]
        _ ≤ dist x (i₁ a) + dist (i₂ a) y := add_le_add (hfl _ _) (hfr _ _)
  induction p using ind with
  | hl x => induction q using ind with
    | hl x' => rw [lift_inl, lift_inl, dist_inl_inl]; exact hfl x x'
    | hr y => rw [lift_inl, lift_inr, dist_inl_inr]; exact hcross x y
  | hr y => induction q using ind with
    | hl x => rw [lift_inr, lift_inl, dist_comm, dist_inr_inl]; exact hcross x y
    | hr y' => rw [lift_inr, lift_inr, dist_inr_inr]; exact hfr y y'

end MetricGlue
end PaperLib.Metric

/-! ### Finite hyperplane decomposition and Reshetnyak double gluing -/

namespace PaperLib.CubicalComplex
namespace MedianCubeSpace

section FiniteInduction
universe u
variable {H : Type u}

private lemma coord_eq_const_of_forall {V : Set (H → Bool)} {h : H} {b : Bool}
    (hb : ∀ v ∈ V, v h = b) (x : MedianCubeSpace V) :
    x.coord h = if b then 1 else 0 := by
  cases b
  · exact ceil_eq_false_iff.1 (hb x.ceil x.ceil_mem)
  · exact floor_eq_true_iff.1 (hb x.floor x.floor_mem)

private lemma activeCoords_ncard_lt {C S : Set (H → Bool)} [IsMedianCubeSet C]
    (hC_fin : C.Finite) (hSC : S ⊆ C) {h : H} (hh : h ∈ activeCoords C)
    (hnot : h ∉ activeCoords S) : (activeCoords S).ncard < (activeCoords C).ncard :=
  Set.ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨activeCoords_mono hSC, fun heq ↦ hnot (heq ▸ hh)⟩)
    (finite_activeCoords_of_finite hC_fin)

private noncomputable def collarMap {C : Set (H → Bool)} (h : H)
    (p : _root_.WithLp 2 (MedianCubeSpace (carrier C h) × Set.Icc (0 : ℝ) 1)) :
    MedianCubeSpace C where
  coord k := @ite _ (k = h) (Classical.propDecidable _) p.snd.val (p.fst.coord k)
  coord_mem_Icc k := by
    by_cases hk : k = h
    · rw [ite_eq_left hk]; exact p.snd.property
    · rw [ite_eq_right hk]; exact p.fst.coord_mem_Icc k
  finite_fracSupp := (p.fst.finite_fracSupp.union (Set.finite_singleton h)).subset fun k hk ↦ by
    by_cases hkh : k = h
    · exact Or.inr hkh
    · rw [mem_ofPred_eq, ite_eq_right hkh] at hk; exact Or.inl hk
  rounding_mem r h0 h1 := by
    let r₀ : H → Bool := fun k ↦ @ite _ (k = h) (Classical.propDecidable _) false (r k)
    have hr₀ : r₀ ∈ carrier C h := by
      refine p.fst.rounding_mem r₀ (fun k hk0 ↦ ?_) (fun k hk1 ↦ ?_)
      · by_cases hkh : k = h
        · dsimp only [r₀]; rw [ite_eq_left hkh]
        · dsimp only [r₀]; rw [ite_eq_right hkh]; exact h0 k (by rw [ite_eq_right hkh]; exact hk0)
      · have hkh : k ≠ h := fun heq ↦ by
          subst heq
          have h0k : p.fst.coord k = 0 :=
            coord_eq_const_of_forall (V := carrier C k) (fun _ hv ↦ hv.2.1) p.fst
          linarith
        dsimp only [r₀]; rw [ite_eq_right hkh]; exact h1 k (by rw [ite_eq_right hkh]; exact hk1)
    cases hrh : r h
    · have : r = r₀ := funext fun k ↦ by
        by_cases hkh : k = h
        · subst hkh; dsimp only [r₀]; rw [ite_eq_left rfl]; exact hrh
        · dsimp only [r₀]; rw [ite_eq_right hkh]
      rw [this]; exact hr₀.1
    · have : r = flipCoord r₀ h := funext fun k ↦ by
        by_cases hkh : k = h
        · subst hkh; rw [flipCoord_self]; dsimp only [r₀]; rw [ite_eq_left rfl]; exact hrh
        · rw [flipCoord_ne _ hkh]; dsimp only [r₀]; rw [ite_eq_right hkh]
      rw [this]; exact hr₀.2.2

private lemma inSameCube_collarMap {C : Set (H → Bool)} (h : H)
    {a b : MedianCubeSpace (carrier C h)} (hab : InSameCube a b) (s t : Set.Icc (0 : ℝ) 1) :
    InSameCube (collarMap h (_root_.WithLp.toLp 2 (a, s)))
      (collarMap h (_root_.WithLp.toLp 2 (b, t))) := by
  intro r h0 h1
  let r₀ : H → Bool := fun k ↦ @ite _ (k = h) (Classical.propDecidable _) false (r k)
  have hr₀ : r₀ ∈ carrier C h := by
    refine hab r₀ (fun k hak hbk ↦ ?_) (fun k hak hbk ↦ ?_)
    · by_cases hkh : k = h
      · dsimp only [r₀]; rw [ite_eq_left hkh]
      · dsimp only [r₀]; rw [ite_eq_right hkh]
        exact h0 k
          (by change @ite _ (k = h) (Classical.propDecidable _) _ _ = 0
              rw [ite_eq_right hkh]; exact hak)
          (by change @ite _ (k = h) (Classical.propDecidable _) _ _ = 0
              rw [ite_eq_right hkh]; exact hbk)
    · have hkh : k ≠ h := fun heq ↦ by
        subst heq
        have h0k : a.coord k = 0 :=
          coord_eq_const_of_forall (V := carrier C k) (fun _ hv ↦ hv.2.1) a
        linarith
      dsimp only [r₀]; rw [ite_eq_right hkh]
      exact h1 k
        (by change @ite _ (k = h) (Classical.propDecidable _) _ _ = 1
            rw [ite_eq_right hkh]; exact hak)
        (by change @ite _ (k = h) (Classical.propDecidable _) _ _ = 1
            rw [ite_eq_right hkh]; exact hbk)
  cases hrh : r h
  · have : r = r₀ := funext fun k ↦ by
      by_cases hkh : k = h
      · subst hkh; dsimp only [r₀]; rw [ite_eq_left rfl]; exact hrh
      · dsimp only [r₀]; rw [ite_eq_right hkh]
    rw [this]; exact hr₀.1
  · have : r = flipCoord r₀ h := funext fun k ↦ by
      by_cases hkh : k = h
      · subst hkh; rw [flipCoord_self]; dsimp only [r₀]; rw [ite_eq_left rfl]; exact hrh
      · rw [flipCoord_ne _ hkh]; dsimp only [r₀]; rw [ite_eq_right hkh]
    rw [this]; exact hr₀.2.2

private lemma l2Dist_collarMap_sq {C : Set (H → Bool)} [IsMedianCubeSet C] (h : H)
    (a b : MedianCubeSpace (carrier C h)) (s t : Set.Icc (0 : ℝ) 1) :
    l2Dist (collarMap h (_root_.WithLp.toLp 2 (a, s)))
      (collarMap h (_root_.WithLp.toLp 2 (b, t))) ^ 2 =
      l2Dist a b ^ 2 + (s.val - t.val) ^ 2 := by
  classical
  have : IsMedianCubeSet (carrier C h) := IsMedianCubeSet.carrier h
  let p := collarMap h (_root_.WithLp.toLp 2 (a, s))
  let q := collarMap h (_root_.WithLp.toLp 2 (b, t))
  let s₀ : Finset H := (finite_coordDiff a b).toFinset.erase h
  have ha0 : a.coord h = 0 := coord_eq_const_of_forall (V := carrier C h) (fun _ hv ↦ hv.2.1) a
  have hb0 : b.coord h = 0 := coord_eq_const_of_forall (V := carrier C h) (fun _ hv ↦ hv.2.1) b
  have hab_s : {k : H | a.coord k ≠ b.coord k} ⊆ (s₀ : Set H) := fun k hk ↦
    Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun heq ↦ hk (heq ▸ ha0.trans hb0.symm),
      (finite_coordDiff a b).mem_toFinset.2 hk⟩)
  have hpq_s : {k : H | p.coord k ≠ q.coord k} ⊆ ((insert h s₀ : Finset H) : Set H) :=
    fun k hk ↦ by
      by_cases hkh : k = h
      · exact Finset.mem_coe.2 (hkh ▸ Finset.mem_insert_self h s₀)
      · refine Finset.mem_coe.2
          (Finset.mem_insert_of_mem (Finset.mem_coe.1 (hab_s fun heq ↦ hk ?_)))
        change @ite _ _ _ _ _ = @ite _ _ _ _ _
        rw [ite_eq_right hkh, ite_eq_right hkh]; exact heq
  rw [l2Dist_sq_eq_sum hpq_s, l2Dist_sq_eq_sum hab_s, Finset.sum_insert (Finset.notMem_erase h _)]
  have hp_h : p.coord h = s.val := by change @ite _ _ _ _ _ = _; rw [ite_eq_left rfl]; rfl
  have hq_h : q.coord h = t.val := by change @ite _ _ _ _ _ = _; rw [ite_eq_left rfl]; rfl
  rw [hp_h, hq_h, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkh : k ≠ h := (Finset.mem_erase.1 hk).1
  have hpk : p.coord k = a.coord k := by change @ite _ _ _ _ _ = _; rw [ite_eq_right hkh]; rfl
  have hqk : q.coord k = b.coord k := by change @ite _ _ _ _ _ = _; rw [ite_eq_right hkh]; rfl
  rw [hpk, hqk]

private lemma collarMap_coord_self {C : Set (H → Bool)} (h : H)
    (p : _root_.WithLp 2 (MedianCubeSpace (carrier C h) × Set.Icc (0 : ℝ) 1)) :
    (collarMap h p).coord h = p.snd.val := by
  change @ite _ (h = h) (Classical.propDecidable _) p.snd.val (p.fst.coord h) = _
  rw [ite_eq_left rfl]

private lemma collarMap_coord_ne {C : Set (H → Bool)} {h k : H} (hk : k ≠ h)
    (p : _root_.WithLp 2 (MedianCubeSpace (carrier C h) × Set.Icc (0 : ℝ) 1)) :
    (collarMap h p).coord k = p.fst.coord k := by
  change @ite _ (k = h) (Classical.propDecidable _) p.snd.val (p.fst.coord k) = _
  rw [ite_eq_right hk]

private lemma dist_collarMap_le {C : Set (H → Bool)} [IsMedianCubeSet C] (h : H)
    (p q : _root_.WithLp 2 (MedianCubeSpace (carrier C h) × Set.Icc (0 : ℝ) 1)) :
    have : IsMedianCubeSet (carrier C h) := IsMedianCubeSet.carrier h
    dist (collarMap h p) (collarMap h q) ≤ dist p q := by
  have : IsMedianCubeSet (carrier C h) := IsMedianCubeSet.carrier h
  have hchain : ∀ (l : List (MedianCubeSpace (carrier C h)))
      (a b : MedianCubeSpace (carrier C h)) (s t : Set.Icc (0 : ℝ) 1),
      IsCubeChain a b l →
      dist (collarMap h (_root_.WithLp.toLp 2 (a, s)))
          (collarMap h (_root_.WithLp.toLp 2 (b, t))) ≤
        Real.sqrt (chainLength a b l ^ 2 + (s.val - t.val) ^ 2) := by
    intro l; induction l with
    | nil =>
      intro a b s t hab
      rw [dist_eq_l2Dist_of_inSameCube (inSameCube_collarMap h hab s t),
        ← Real.sqrt_sq (l2Dist_nonneg _ _), l2Dist_collarMap_sq h a b s t]; rfl
    | cons z zs ih =>
      rintro a b s t ⟨haz, hzb⟩
      set d₁ := l2Dist a z; set d₂ := chainLength z b zs
      have hd₁ : 0 ≤ d₁ := l2Dist_nonneg a z
      have hd₂ : 0 ≤ d₂ := chainLength_nonneg z b zs
      change dist _ _ ≤ Real.sqrt ((d₁ + d₂) ^ 2 + (s.val - t.val) ^ 2)
      rcases (add_nonneg hd₁ hd₂).eq_or_lt with hL0 | hLpos
      · have hd10 : d₁ = 0 := by linarith
        obtain rfl : a = z := l2Dist_eq_zero_iff.1 hd10
        simpa only [hd10, zero_add] using ih a b s t hzb
      · set L := d₁ + d₂
        have hLne : d₁ + d₂ ≠ 0 := hLpos.ne'
        have hu_mem : (d₂ / L) * s.val + (d₁ / L) * t.val ∈ Set.Icc (0 : ℝ) 1 := by
          have hw1 : 0 ≤ d₂ / L := div_nonneg hd₂ hLpos.le
          have hw2 : 0 ≤ d₁ / L := div_nonneg hd₁ hLpos.le
          have hsum : d₂ / L + d₁ / L = 1 := by simp only [L]; field_simp [hLne]; ring
          exact ⟨by nlinarith [s.property.1, t.property.1], by nlinarith [s.property.2,
              t.property.2]⟩
        let u : Set.Icc (0 : ℝ) 1 := ⟨(d₂ / L) * s.val + (d₁ / L) * t.val, hu_mem⟩
        have hsu : s.val - u.val = (d₁ / L) * (s.val - t.val) := by
          change s.val - ((d₂ / L) * s.val + (d₁ / L) * t.val) = _
          simp only [L]; field_simp [hLne]; ring
        have hut : u.val - t.val = (d₂ / L) * (s.val - t.val) := by
          change ((d₂ / L) * s.val + (d₁ / L) * t.val) - t.val = _
          simp only [L]; field_simp [hLne]; ring
        have hstep1 : dist (collarMap h (_root_.WithLp.toLp 2 (a, s)))
            (collarMap h (_root_.WithLp.toLp 2 (z, u))) ≤
            (d₁ / L) * Real.sqrt (L ^ 2 + (s.val - t.val) ^ 2) := by
          rw [dist_eq_l2Dist_of_inSameCube (inSameCube_collarMap h haz s u),
            ← Real.sqrt_sq (l2Dist_nonneg _ _), l2Dist_collarMap_sq h a z s u, hsu]
          have hfac : d₁ ^ 2 + ((d₁ / L) * (s.val - t.val)) ^ 2 =
              (d₁ / L) ^ 2 * (L ^ 2 + (s.val - t.val) ^ 2) := by field_simp [hLpos.ne']
          rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hd₁ hLpos.le)]
        have hstep2 : dist (collarMap h (_root_.WithLp.toLp 2 (z, u)))
            (collarMap h (_root_.WithLp.toLp 2 (b, t))) ≤
            (d₂ / L) * Real.sqrt (L ^ 2 + (s.val - t.val) ^ 2) := by
          refine (ih z b u t hzb).trans_eq ?_
          rw [hut]
          have hfac : d₂ ^ 2 + ((d₂ / L) * (s.val - t.val)) ^ 2 =
              (d₂ / L) ^ 2 * (L ^ 2 + (s.val - t.val) ^ 2) := by field_simp [hLpos.ne']
          rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hd₂ hLpos.le)]
        have hsum : d₁ / L + d₂ / L = 1 := by simp only [L]; field_simp [hLne]
        calc dist (collarMap h (_root_.WithLp.toLp 2 (a, s)))
              (collarMap h (_root_.WithLp.toLp 2 (b, t)))
            ≤ dist (collarMap h (_root_.WithLp.toLp 2 (a, s)))
                (collarMap h (_root_.WithLp.toLp 2 (z, u))) +
              dist (collarMap h (_root_.WithLp.toLp 2 (z, u)))
                (collarMap h (_root_.WithLp.toLp 2 (b, t))) :=
                dist_triangle _ _ _
          _ ≤ (d₁ / L) * Real.sqrt (L ^ 2 + (s.val - t.val) ^ 2) +
              (d₂ / L) * Real.sqrt (L ^ 2 + (s.val - t.val) ^ 2) := add_le_add hstep1 hstep2
          _ = Real.sqrt (L ^ 2 + (s.val - t.val) ^ 2) := by rw [← add_mul, hsum, one_mul]
  have hsq : dist (collarMap h p) (collarMap h q) ^ 2 ≤ dist p q ^ 2 := by
    rw [PaperLib.WithLp.prod_dist_sq_eq]
    have hsnd : dist p.snd q.snd ^ 2 = (p.snd.val - q.snd.val) ^ 2 := by
      rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
    rw [hsnd]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := min 1 (ε / (2 * dist p.fst q.fst + 2))
    have hδ : 0 < δ :=
      lt_min one_pos (div_pos hε (by linarith [dist_nonneg (x := p.fst) (y := q.fst)]))
    have hne : {d : ℝ | ∃ l, IsCubeChain p.fst q.fst l ∧ chainLength p.fst q.fst l = d}.Nonempty :=
      let ⟨l, hl⟩ := exists_isCubeChain p.fst q.fst; ⟨_, l, hl, rfl⟩
    have hbdd : BddBelow {d : ℝ | ∃ l, IsCubeChain p.fst q.fst l ∧ chainLength p.fst q.fst l = d} :=
      ⟨0, by rintro _ ⟨l, _, rfl⟩; exact chainLength_nonneg _ _ l⟩
    obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd hne).1
      (lt_add_of_pos_right (dist p.fst q.fst) hδ)
    have hle := pow_le_pow_left₀ dist_nonneg (hchain l p.fst q.fst p.snd q.snd hl) 2
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hle
    have hp_eq : _root_.WithLp.toLp 2 (p.fst, p.snd) = p := rfl
    have hq_eq : _root_.WithLp.toLp 2 (q.fst, q.snd) = q := rfl
    rw [hp_eq, hq_eq] at hle
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ * (2 * dist p.fst q.fst + 2) ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (by linarith [dist_nonneg (x := p.fst) (y := q.fst)])).trans_eq
        (div_mul_cancel₀ ε (by linarith [dist_nonneg (x := p.fst) (y := q.fst)]))
    have hcl_sq : chainLength p.fst q.fst l ^ 2 ≤ dist p.fst q.fst ^ 2 + ε := by
      have hnonneg : 0 ≤ chainLength p.fst q.fst l := chainLength_nonneg _ _ l
      nlinarith
    linarith
  nlinarith [dist_nonneg (x := collarMap h p) (y := collarMap h q), dist_nonneg (x := p) (y := q)]

private def upperCarrier (C : Set (H → Bool)) (h : H) : Set (H → Bool) :=
  {v ∈ C | v h = true ∧ flipCoord v h ∈ C}

private lemma isConvexIn_upperCarrier {C : Set (H → Bool)} [IsMedianCubeSet C] (h : H) :
    IsConvexIn (halfspace C h true) (upperCarrier C h) := by
  intro u v w hu hv hw hbet
  refine ⟨hw.1, hw.2, ?_⟩
  have hmed : Subcube.median (flipCoord u h) (flipCoord v h) w = flipCoord w h := by
    ext k; by_cases hk : k = h
    · subst hk; simp [hu.2.1, hv.2.1, hw.2]
    · simp only [Subcube.median_apply, flipCoord_ne _ hk]
      by_cases huv : u k = v k
      · rw [huv, hbet k huv, huv, Bool.median3_self_left]
      · cases hu' : u k <;> cases hv' : v k <;> simp [hu', hv'] at huv ⊢
  rw [← hmed]
  exact IsMedianCubeSet.isMedianClosed hu.2.2 hv.2.2 hw.1

private noncomputable def flipToUpper {C : Set (H → Bool)} (h : H)
    (a : MedianCubeSpace (carrier C h)) : MedianCubeSpace (upperCarrier C h) where
  coord k := @ite _ (k = h) (Classical.propDecidable _) 1 (a.coord k)
  coord_mem_Icc k := by
    by_cases hk : k = h
    · rw [ite_eq_left hk]; exact ⟨zero_le_one, le_rfl⟩
    · rw [ite_eq_right hk]; exact a.coord_mem_Icc k
  finite_fracSupp := a.finite_fracSupp.subset fun k hk ↦ by
    rw [mem_ofPred_eq] at hk ⊢
    by_cases hkh : k = h
    · rw [ite_eq_left hkh] at hk; linarith [hk.2]
    · rwa [ite_eq_right hkh] at hk
  rounding_mem r h0 h1 := by
    have hrh : r h = true := h1 h (by rw [ite_eq_left rfl])
    have ha0 : a.coord h = 0 := coord_eq_const_of_forall (V := carrier C h) (fun _ hv ↦ hv.2.1) a
    have hfl : flipCoord r h ∈ carrier C h := by
      refine a.rounding_mem (flipCoord r h) (fun k hk0 ↦ ?_) (fun k hk1 ↦ ?_)
      · by_cases hkh : k = h
        · subst hkh; rw [flipCoord_self, hrh]; rfl
        · rw [flipCoord_ne _ hkh]; exact h0 k (by rw [ite_eq_right hkh]; exact hk0)
      · have hkh : k ≠ h := fun heq ↦ by subst heq; linarith
        rw [flipCoord_ne _ hkh]; exact h1 k (by rw [ite_eq_right hkh]; exact hk1)
    exact ⟨by simpa only [flipCoord_flipCoord] using hfl.2.2, hrh, hfl.1⟩

private noncomputable def flipFromUpper {C : Set (H → Bool)} (h : H)
    (b : MedianCubeSpace (upperCarrier C h)) : MedianCubeSpace (carrier C h) where
  coord k := @ite _ (k = h) (Classical.propDecidable _) 0 (b.coord k)
  coord_mem_Icc k := by
    by_cases hk : k = h
    · rw [ite_eq_left hk]; exact ⟨le_rfl, zero_le_one⟩
    · rw [ite_eq_right hk]; exact b.coord_mem_Icc k
  finite_fracSupp := b.finite_fracSupp.subset fun k hk ↦ by
    rw [mem_ofPred_eq] at hk ⊢
    by_cases hkh : k = h
    · rw [ite_eq_left hkh] at hk; linarith [hk.1]
    · rwa [ite_eq_right hkh] at hk
  rounding_mem r h0 h1 := by
    have hrh : r h = false := h0 h (by rw [ite_eq_left rfl])
    have hb1 : b.coord h = 1 :=
      coord_eq_const_of_forall (V := upperCarrier C h) (fun _ hv ↦ hv.2.1) b
    have hfl : flipCoord r h ∈ upperCarrier C h := by
      refine b.rounding_mem (flipCoord r h) (fun k hk0 ↦ ?_) (fun k hk1 ↦ ?_)
      · have hkh : k ≠ h := fun heq ↦ by subst heq; linarith
        rw [flipCoord_ne _ hkh]; exact h0 k (by rw [ite_eq_right hkh]; exact hk0)
      · by_cases hkh : k = h
        · subst hkh; rw [flipCoord_self, hrh]; rfl
        · rw [flipCoord_ne _ hkh]; exact h1 k (by rw [ite_eq_right hkh]; exact hk1)
    exact ⟨by simpa only [flipCoord_flipCoord] using hfl.2.2, hrh, hfl.1⟩

private noncomputable def flipCarrierIso {C : Set (H → Bool)} [IsMedianCubeSet C] (h : H) :
    have : IsMedianCubeSet (carrier C h) := IsMedianCubeSet.carrier h
    have : IsMedianCubeSet (halfspace C h true) := IsMedianCubeSet.halfspace h true
    have : IsMedianCubeSet (upperCarrier C h) :=
      IsMedianCubeSet.of_isConvexIn (V := halfspace C h true) (fun _ hv ↦ ⟨hv.1, hv.2.1⟩)
        (isConvexIn_upperCarrier h)
    MedianCubeSpace (carrier C h) ≃ᵢ MedianCubeSpace (upperCarrier C h) := by
  have : IsMedianCubeSet (carrier C h) := IsMedianCubeSet.carrier h
  have : IsMedianCubeSet (halfspace C h true) := IsMedianCubeSet.halfspace h true
  have : IsMedianCubeSet (upperCarrier C h) :=
    IsMedianCubeSet.of_isConvexIn (V := halfspace C h true) (fun _ hv ↦ ⟨hv.1, hv.2.1⟩)
      (isConvexIn_upperCarrier h)
  have hleft : ∀ a : MedianCubeSpace (carrier C h), flipFromUpper h (flipToUpper h a) = a := by
    intro a; ext k
    change @ite _ (k = h) (Classical.propDecidable _) 0
      (@ite _ (k = h) (Classical.propDecidable _) 1 (a.coord k)) = a.coord k
    by_cases hk : k = h
    · subst hk; rw [ite_eq_left rfl]
      exact (coord_eq_const_of_forall (V := carrier C k) (fun _ hv ↦ hv.2.1) a).symm
    · rw [ite_eq_right hk, ite_eq_right hk]
  have hright : ∀ b : MedianCubeSpace (upperCarrier C h),
      flipToUpper h (flipFromUpper h b) = b := by
    intro b; ext k
    change @ite _ (k = h) (Classical.propDecidable _) 1
      (@ite _ (k = h) (Classical.propDecidable _) 0 (b.coord k)) = b.coord k
    by_cases hk : k = h
    · subst hk; rw [ite_eq_left rfl]
      exact (coord_eq_const_of_forall (V := upperCarrier C k) (fun _ hv ↦ hv.2.1) b).symm
    · rw [ite_eq_right hk, ite_eq_right hk]
  have hl2 (a b : MedianCubeSpace (carrier C h)) :
      l2Dist (flipToUpper h a) (flipToUpper h b) = l2Dist a b := by
    simp only [l2Dist_def]; congr 1; refine finsum_congr fun k ↦ ?_
    change (@ite _ (k = h) (Classical.propDecidable _) 1 (a.coord k) -
      @ite _ (k = h) (Classical.propDecidable _) 1 (b.coord k)) ^ 2 = _
    by_cases hk : k = h
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl,
        coord_eq_const_of_forall (V := carrier C k) (fun _ hv ↦ hv.2.1) a,
        coord_eq_const_of_forall (V := carrier C k) (fun _ hv ↦ hv.2.1) b]; simp
    · rw [ite_eq_right hk, ite_eq_right hk]
  have hsc (a b : MedianCubeSpace (carrier C h)) (hab : InSameCube a b) :
      InSameCube (flipToUpper h a) (flipToUpper h b) := by
    intro r h0 h1
    have hrh : r h = true := h1 h
      (by change @ite _ (h = h) (Classical.propDecidable _) 1 _ = 1; rw [ite_eq_left rfl])
      (by change @ite _ (h = h) (Classical.propDecidable _) 1 _ = 1; rw [ite_eq_left rfl])
    have ha0 : a.coord h = 0 := coord_eq_const_of_forall (V := carrier C h) (fun _ hv ↦ hv.2.1) a
    have hfl : flipCoord r h ∈ carrier C h := by
      refine hab (flipCoord r h) (fun k ha hb ↦ ?_) (fun k ha hb ↦ ?_)
      · by_cases hk : k = h
        · subst hk; rw [flipCoord_self, hrh]; rfl
        · rw [flipCoord_ne _ hk]
          exact h0 k
            (by change @ite _ (k = h) (Classical.propDecidable _) 1 _ = 0
                rw [ite_eq_right hk]; exact ha)
            (by change @ite _ (k = h) (Classical.propDecidable _) 1 _ = 0
                rw [ite_eq_right hk]; exact hb)
      · have hk : k ≠ h := fun heq ↦ by subst heq; linarith
        rw [flipCoord_ne _ hk]
        exact h1 k
          (by change @ite _ (k = h) (Classical.propDecidable _) 1 _ = 1
              rw [ite_eq_right hk]; exact ha)
          (by change @ite _ (k = h) (Classical.propDecidable _) 1 _ = 1
              rw [ite_eq_right hk]; exact hb)
    exact ⟨by simpa only [flipCoord_flipCoord] using hfl.2.2, hrh, hfl.1⟩
  have hsc' (a b : MedianCubeSpace (upperCarrier C h)) (hab : InSameCube a b) :
      InSameCube (flipFromUpper h a) (flipFromUpper h b) := by
    intro r h0 h1
    have hrh : r h = false := h0 h
      (by change @ite _ (h = h) (Classical.propDecidable _) 0 _ = 0; rw [ite_eq_left rfl])
      (by change @ite _ (h = h) (Classical.propDecidable _) 0 _ = 0; rw [ite_eq_left rfl])
    have ha1 : a.coord h = 1 :=
      coord_eq_const_of_forall (V := upperCarrier C h) (fun _ hv ↦ hv.2.1) a
    have hfl : flipCoord r h ∈ upperCarrier C h := by
      refine hab (flipCoord r h) (fun k ha hb ↦ ?_) (fun k ha hb ↦ ?_)
      · have hk : k ≠ h := fun heq ↦ by subst heq; linarith
        rw [flipCoord_ne _ hk]
        exact h0 k
          (by change @ite _ (k = h) (Classical.propDecidable _) 0 _ = 0
              rw [ite_eq_right hk]; exact ha)
          (by change @ite _ (k = h) (Classical.propDecidable _) 0 _ = 0
              rw [ite_eq_right hk]; exact hb)
      · by_cases hk : k = h
        · subst hk; rw [flipCoord_self, hrh]; rfl
        · rw [flipCoord_ne _ hk]
          exact h1 k
            (by change @ite _ (k = h) (Classical.propDecidable _) 0 _ = 1
                rw [ite_eq_right hk]; exact ha)
            (by change @ite _ (k = h) (Classical.propDecidable _) 0 _ = 1
                rw [ite_eq_right hk]; exact hb)
    exact ⟨by simpa only [flipCoord_flipCoord] using hfl.2.2, hrh, hfl.1⟩
  have hle1 (a b : MedianCubeSpace (carrier C h)) :
      dist (flipToUpper h a) (flipToUpper h b) ≤ dist a b := by
    refine le_dist_of_forall_chainLength fun l hl ↦ ?_
    have hmap : ∀ {x y : MedianCubeSpace (carrier C h)} {zs}, IsCubeChain x y zs →
        IsCubeChain (flipToUpper h x) (flipToUpper h y) (zs.map (flipToUpper h)) ∧
          chainLength (flipToUpper h x) (flipToUpper h y) (zs.map (flipToUpper h)) =
            chainLength x y zs := by
      intro x y zs; induction zs generalizing x with
      | nil => exact fun hxy ↦ ⟨hsc x y hxy, hl2 x y⟩
      | cons _ _ ih =>
        rintro ⟨h1, h2⟩; obtain ⟨hc, hcl⟩ := ih h2
        exact ⟨⟨hsc _ _ h1, hc⟩, by simp only [List.map_cons, chainLength_cons, hl2, hcl]⟩
    obtain ⟨hc, hcl⟩ := hmap hl; exact (dist_le_chainLength hc).trans_eq hcl
  have hle2 (a b : MedianCubeSpace (upperCarrier C h)) :
      dist (flipFromUpper h a) (flipFromUpper h b) ≤ dist a b := by
    refine le_dist_of_forall_chainLength fun l hl ↦ ?_
    have hl2' (x y : MedianCubeSpace (upperCarrier C h)) :
        l2Dist (flipFromUpper h x) (flipFromUpper h y) = l2Dist x y := by
      rw [← hl2, hright x, hright y]
    have hmap : ∀ {x y : MedianCubeSpace (upperCarrier C h)} {zs}, IsCubeChain x y zs →
        IsCubeChain (flipFromUpper h x) (flipFromUpper h y) (zs.map (flipFromUpper h)) ∧
          chainLength (flipFromUpper h x) (flipFromUpper h y) (zs.map (flipFromUpper h)) =
            chainLength x y zs := by
      intro x y zs; induction zs generalizing x with
      | nil => exact fun hxy ↦ ⟨hsc' x y hxy, hl2' x y⟩
      | cons _ _ ih =>
        rintro ⟨h1, h2⟩; obtain ⟨hc, hcl⟩ := ih h2
        exact ⟨⟨hsc' _ _ h1, hc⟩, by simp only [List.map_cons, chainLength_cons, hl2', hcl]⟩
    obtain ⟨hc, hcl⟩ := hmap hl; exact (dist_le_chainLength hc).trans_eq hcl
  refine ⟨⟨flipToUpper h, flipFromUpper h, hleft, hright⟩, Isometry.of_dist_eq fun a b ↦
    le_antisymm (hle1 a b) ?_⟩
  simpa only [hleft] using hle2 (flipToUpper h a) (flipToUpper h b)

private noncomputable def zeroAt {C : Set (H → Bool)} (h : H) (x : MedianCubeSpace C)
    (ha : ∀ r : H → Bool,
      (∀ k, (@ite _ (k = h) (Classical.propDecidable _) (0 : ℝ) (x.coord k)) = 0 → r k = false) →
      (∀ k, (@ite _ (k = h) (Classical.propDecidable _) (0 : ℝ) (x.coord k)) = 1 → r k = true) →
      r ∈ carrier C h) : MedianCubeSpace (carrier C h) :=
  ⟨fun k ↦ @ite _ (k = h) (Classical.propDecidable _) 0 (x.coord k),
    fun k ↦ by
      by_cases hk : k = h
      · rw [ite_eq_left hk]; exact ⟨le_rfl, zero_le_one⟩
      · rw [ite_eq_right hk]; exact x.coord_mem_Icc k,
    x.finite_fracSupp.subset fun k hk ↦ by
      rw [mem_ofPred_eq] at hk ⊢
      by_cases hk' : k = h
      · rw [ite_eq_left hk'] at hk; linarith [hk.1]
      · rwa [ite_eq_right hk'] at hk,
    ha⟩

private lemma zeroAt_coord_self {C : Set (H → Bool)} (h : H) (x : MedianCubeSpace C) (ha) :
    (zeroAt h x ha).coord h = 0 := by
  change @ite _ (h = h) (Classical.propDecidable _) 0 (x.coord h) = 0; rw [ite_eq_left rfl]

private lemma zeroAt_coord_ne {C : Set (H → Bool)} {h k : H} (hk : k ≠ h)
    (x : MedianCubeSpace C) (ha) : (zeroAt h x ha).coord k = x.coord k := by
  change @ite _ (k = h) (Classical.propDecidable _) 0 (x.coord k) = x.coord k; rw [ite_eq_right hk]

private lemma zeroAt_mem_of_inSameCube {C : Set (H → Bool)} {h : H} {x y : MedianCubeSpace C}
    (hxy : InSameCube x y) (h00 : ¬(x.coord h = 0 ∧ y.coord h = 0))
    (h11 : ¬(x.coord h = 1 ∧ y.coord h = 1)) (r : H → Bool)
    (hr0 : ∀ k, (@ite _ (k = h) (Classical.propDecidable _) (0 : ℝ) (x.coord k)) = 0 →
      (@ite _ (k = h) (Classical.propDecidable _) (0 : ℝ) (y.coord k)) = 0 → r k = false)
    (hr1 : ∀ k, (@ite _ (k = h) (Classical.propDecidable _) (0 : ℝ) (x.coord k)) = 1 →
      (@ite _ (k = h) (Classical.propDecidable _) (0 : ℝ) (y.coord k)) = 1 → r k = true) :
    r ∈ carrier C h := by
  have hrh : r h = false := hr0 h (by rw [ite_eq_left rfl]) (by rw [ite_eq_left rfl])
  refine ⟨hxy r (fun k hxk hyk ↦ ?_) (fun k hxk hyk ↦ ?_), hrh,
    hxy (flipCoord r h) (fun k hxk hyk ↦ ?_) (fun k hxk hyk ↦ ?_)⟩
  · have hkh : k ≠ h := fun heq ↦ h00 ⟨heq ▸ hxk, heq ▸ hyk⟩
    exact hr0 k (by rw [ite_eq_right hkh]; exact hxk) (by rw [ite_eq_right hkh]; exact hyk)
  · have hkh : k ≠ h := fun heq ↦ h11 ⟨heq ▸ hxk, heq ▸ hyk⟩
    exact hr1 k (by rw [ite_eq_right hkh]; exact hxk) (by rw [ite_eq_right hkh]; exact hyk)
  · have hkh : k ≠ h := fun heq ↦ h00 ⟨heq ▸ hxk, heq ▸ hyk⟩
    rw [flipCoord_ne _ hkh]
    exact hr0 k (by rw [ite_eq_right hkh]; exact hxk) (by rw [ite_eq_right hkh]; exact hyk)
  · have hkh : k ≠ h := fun heq ↦ h11 ⟨heq ▸ hxk, heq ▸ hyk⟩
    rw [flipCoord_ne _ hkh]
    exact hr1 k (by rw [ite_eq_right hkh]; exact hxk) (by rw [ite_eq_right hkh]; exact hyk)

private lemma isometry_toLp_const {X : Type*} [PseudoMetricSpace X] (t : Set.Icc (0 : ℝ) 1) :
    Isometry (fun x : X ↦ _root_.WithLp.toLp 2 (x, t)) :=
  Isometry.of_dist_eq fun a b ↦ by
    have hsq :=
      PaperLib.WithLp.prod_dist_sq_eq (_root_.WithLp.toLp 2 (a, t)) (_root_.WithLp.toLp 2 (b, t))
    simp only [_root_.WithLp.toLp_fst, _root_.WithLp.toLp_snd, dist_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    nlinarith [dist_nonneg (x := _root_.WithLp.toLp 2 (a, t)) (y := _root_.WithLp.toLp 2 (b, t)),
      dist_nonneg (x := a) (y := b)]

/-- Simultaneous compactness and $\mathrm{CAT}(0)$ theorem for every finite median cube set, proved
by strong induction on `(activeCoords C).ncard` and two applications of Reshetnyak's gluing
theorem. -/
private lemma finite_compact_and_catZero :
    ∀ n : ℕ, ∀ (C : Set (H → Bool)) [IsMedianCubeSet C], C.Finite → (activeCoords C).ncard = n →
      CompactSpace (MedianCubeSpace C) ∧ TauCeti.IsCATZeroSpace (MedianCubeSpace C) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro C hC_med hC_fin hcard
    rcases (activeCoords C).eq_empty_or_nonempty with hemp | ⟨h, hh⟩
    · have hsub : Subsingleton (MedianCubeSpace C) := ⟨fun x y ↦ by
        ext k
        have hconst : ∀ v ∈ C, v k = x.floor k := fun v hv ↦ by_contra fun hne ↦ by
          have hmem : k ∈ activeCoords C := ⟨v, hv, x.floor, x.floor_mem, hne⟩
          rw [hemp] at hmem; exact hmem
        rw [coord_eq_const_of_forall hconst x, coord_eq_const_of_forall hconst y]⟩
      have hgeod : TauCeti.IsGeodesicSpace (MedianCubeSpace C) := ⟨fun x y ↦ by
        obtain rfl := Subsingleton.elim x y
        exact ⟨fun _ ↦ x, rfl, rfl, fun _ _ _ _ ↦ by simp⟩⟩
      exact ⟨Finite.compactSpace,
        { toIsGeodesicSpace := hgeod
          dist_sq_le_of_dist_eq_half := fun {x y m} _ _ z ↦ by
            obtain rfl := Subsingleton.elim x y
            obtain rfl := Subsingleton.elim x m
            obtain rfl := Subsingleton.elim x z
            simp }⟩
    · let C₀ := halfspace C h false; let C₁ := halfspace C h true; let A := carrier C h
      have hC₀_med : IsMedianCubeSet C₀ := IsMedianCubeSet.halfspace h false
      have hC₁_med : IsMedianCubeSet C₁ := IsMedianCubeSet.halfspace h true
      have hA_med : IsMedianCubeSet A := IsMedianCubeSet.carrier h
      have hA_ne : A.Nonempty := nonempty_carrier_of_mem_activeCoords hh
      have ⟨u₀, hu₀⟩ := hA_ne
      have hC₀_fin : C₀.Finite := hC_fin.subset (halfspace_subset C h false)
      have hC₁_fin : C₁.Finite := hC_fin.subset (halfspace_subset C h true)
      have hA_fin : A.Finite := hC_fin.subset (carrier_subset C h)
      have hnotA : h ∉ activeCoords A := fun ⟨_, hu, _, hv, hne⟩ ↦ hne (hu.2.1.trans hv.2.1.symm)
      have hnot₀ : h ∉ activeCoords C₀ := fun ⟨_, hu, _, hv, hne⟩ ↦ hne (hu.2.trans hv.2.symm)
      have hnot₁ : h ∉ activeCoords C₁ := fun ⟨_, hu, _, hv, hne⟩ ↦ hne (hu.2.trans hv.2.symm)
      obtain ⟨hcomp₀, hcat₀⟩ := ih _ (hcard ▸ activeCoords_ncard_lt hC_fin
        (halfspace_subset C h false) hh hnot₀) C₀ hC₀_fin rfl
      obtain ⟨hcomp₁, hcat₁⟩ := ih _ (hcard ▸ activeCoords_ncard_lt hC_fin
        (halfspace_subset C h true) hh hnot₁) C₁ hC₁_fin rfl
      obtain ⟨hcompA, hcatA⟩ := ih _ (hcard ▸ activeCoords_ncard_lt hC_fin
        (carrier_subset C h) hh hnotA) A hA_fin rfl
      have hneA : Nonempty (MedianCubeSpace A) := ⟨vertex hu₀⟩
      have hcompA_compl : CompleteSpace (MedianCubeSpace A) := inferInstance
      have hA_conv₀ : IsConvexIn C₀ A := fun _ _ _ hu hv hw hbet ↦
        isConvexIn_carrier h hu hv hw.1 hbet
      let i₀ : MedianCubeSpace A → MedianCubeSpace C₀ := incl (carrier_subset_halfspace C h)
      have hi₀ : Isometry i₀ := isometry_incl (carrier_subset_halfspace C h) hA_fin hA_ne hA_conv₀
      have hconv_i₀ : _root_.Metric.IsGeodesicallyConvex (Set.range i₀) :=
        PaperLib.Metric.isGeodesicallyConvex_range_of_retract hi₀
          (gateRetract_incl (carrier_subset_halfspace C h) hA_fin hA_ne hA_conv₀)
          (dist_gateRetract_le (carrier_subset_halfspace C h) hA_fin hA_ne hA_conv₀)
      let j₀ : MedianCubeSpace A → _root_.WithLp 2 (MedianCubeSpace A × Set.Icc (0 : ℝ) 1) :=
        fun a ↦ _root_.WithLp.toLp 2 (a, ⟨0, le_rfl, zero_le_one⟩)
      have hj₀ : Isometry j₀ := isometry_toLp_const ⟨0, le_rfl, zero_le_one⟩
      have hcompIcc : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
      have hcompCollar :
          CompactSpace (_root_.WithLp 2 (MedianCubeSpace A × Set.Icc (0 : ℝ) 1)) :=
        (_root_.WithLp.homeomorphProd 2 (MedianCubeSpace A) (Set.Icc (0 : ℝ) 1)).symm.compactSpace
      have hcatCollar :
          TauCeti.IsCATZeroSpace (_root_.WithLp 2 (MedianCubeSpace A × Set.Icc (0 : ℝ) 1)) :=
        inferInstance
      have hconv_j₀ : _root_.Metric.IsGeodesicallyConvex (Set.range j₀) :=
        PaperLib.Metric.isGeodesicallyConvex_range_of_retract hj₀ (fun _ ↦ rfl)
          (fun p q ↦ _root_.WithLp.dist_fst_le p q)
      let G₁ := PaperLib.Metric.MetricGlue hi₀ hj₀
      have hcompG₁ : CompactSpace G₁ := PaperLib.Metric.MetricGlue.compactSpace hi₀ hj₀
      have hcatG₁ : TauCeti.IsCATZeroSpace G₁ :=
        PaperLib.Metric.MetricGlue.isCATZeroSpace hi₀ hj₀ hconv_i₀ hconv_j₀
      let i₁ : MedianCubeSpace A → G₁ := fun a ↦
        PaperLib.Metric.MetricGlue.inr hi₀ hj₀
          (_root_.WithLp.toLp 2 (a, ⟨1, zero_le_one, le_rfl⟩))
      have hi₁ : Isometry i₁ := (PaperLib.Metric.MetricGlue.isometry_inr hi₀ hj₀).comp
        (isometry_toLp_const ⟨1, zero_le_one, le_rfl⟩)
      let r₁ : G₁ → MedianCubeSpace A := PaperLib.Metric.MetricGlue.lift hi₀ hj₀
        (gateRetract (carrier_subset_halfspace C h) hA_fin hA_ne hA_conv₀) (fun p ↦ p.fst)
        (fun a ↦ gateRetract_incl (carrier_subset_halfspace C h) hA_fin hA_ne hA_conv₀ a)
      have hconv_i₁ : _root_.Metric.IsGeodesicallyConvex (Set.range i₁) :=
        PaperLib.Metric.isGeodesicallyConvex_range_of_retract (r := r₁) hi₁
          (fun a ↦ PaperLib.Metric.MetricGlue.lift_inr hi₀ hj₀ _ _ _ _)
          (PaperLib.Metric.MetricGlue.dist_lift_le hi₀ hj₀ _
            (dist_gateRetract_le (carrier_subset_halfspace C h) hA_fin hA_ne hA_conv₀)
            (fun p q ↦ _root_.WithLp.dist_fst_le p q))
      let A₁ := upperCarrier C h
      have hA₁_sub : A₁ ⊆ C₁ := fun _ hv ↦ ⟨hv.1, hv.2.1⟩
      have hA₁_fin : A₁.Finite := hC₁_fin.subset hA₁_sub
      have hA₁_ne : A₁.Nonempty := ⟨flipCoord u₀ h, hu₀.2.2, by simp [hu₀.2.1], by simp [hu₀.1]⟩
      have hA₁_conv : IsConvexIn C₁ A₁ := isConvexIn_upperCarrier h
      have hA₁_med : IsMedianCubeSet A₁ := IsMedianCubeSet.of_isConvexIn hA₁_sub hA₁_conv
      let eA : MedianCubeSpace A ≃ᵢ MedianCubeSpace A₁ := flipCarrierIso h
      let j₁ : MedianCubeSpace A → MedianCubeSpace C₁ := fun a ↦ incl hA₁_sub (eA a)
      have hj₁ : Isometry j₁ := (isometry_incl hA₁_sub hA₁_fin hA₁_ne hA₁_conv).comp eA.isometry
      have hconv_j₁ : _root_.Metric.IsGeodesicallyConvex (Set.range j₁) :=
        PaperLib.Metric.isGeodesicallyConvex_range_of_retract
          (r := fun x ↦ eA.symm (gateRetract hA₁_sub hA₁_fin hA₁_ne hA₁_conv x)) hj₁
          (fun a ↦ by simp only [j₁, gateRetract_incl, IsometryEquiv.symm_apply_apply])
          (fun x y ↦ by
            rw [eA.symm.isometry.dist_eq]
            exact dist_gateRetract_le hA₁_sub hA₁_fin hA₁_ne hA₁_conv x y)
      let G₂ := PaperLib.Metric.MetricGlue hi₁ hj₁
      have hcompG₂ : CompactSpace G₂ := PaperLib.Metric.MetricGlue.compactSpace hi₁ hj₁
      have hcatG₂ : TauCeti.IsCATZeroSpace G₂ :=
        PaperLib.Metric.MetricGlue.isCATZeroSpace hi₁ hj₁ hconv_i₁ hconv_j₁
      let Φ₁ : G₁ → MedianCubeSpace C := PaperLib.Metric.MetricGlue.lift hi₀ hj₀
        (incl (halfspace_subset C h false)) (collarMap h) (fun a ↦ by
          ext k; by_cases hk : k = h
          · subst hk; rw [collarMap_coord_self]
            exact coord_eq_const_of_forall (V := carrier C k) (fun _ hv ↦ hv.2.1) a
          · rw [collarMap_coord_ne hk]; rfl)
      have hΦ₁_lip : ∀ p q : G₁, dist (Φ₁ p) (Φ₁ q) ≤ dist p q :=
        PaperLib.Metric.MetricGlue.dist_lift_le hi₀ hj₀ _
          (dist_incl_le (halfspace_subset C h false)) (dist_collarMap_le h)
      let Φ : G₂ → MedianCubeSpace C := PaperLib.Metric.MetricGlue.lift hi₁ hj₁
        Φ₁ (incl (halfspace_subset C h true)) (fun a ↦ by
          dsimp only [Φ₁, i₁]; rw [PaperLib.Metric.MetricGlue.lift_inr]; ext k; rfl)
      have hΦ_l₀ (x₀ : MedianCubeSpace C₀) :
          Φ (PaperLib.Metric.MetricGlue.inl hi₁ hj₁
              (PaperLib.Metric.MetricGlue.inl hi₀ hj₀ x₀)) =
            incl (halfspace_subset C h false) x₀ := by
        dsimp only [Φ, Φ₁]
        rw [PaperLib.Metric.MetricGlue.lift_inl, PaperLib.Metric.MetricGlue.lift_inl]
      have hΦ_mid (ap : _root_.WithLp 2 (MedianCubeSpace A × Set.Icc (0 : ℝ) 1)) :
          Φ (PaperLib.Metric.MetricGlue.inl hi₁ hj₁
              (PaperLib.Metric.MetricGlue.inr hi₀ hj₀ ap)) =
            collarMap h ap := by
        dsimp only [Φ, Φ₁]
        rw [PaperLib.Metric.MetricGlue.lift_inl, PaperLib.Metric.MetricGlue.lift_inr]
      have hΦ_r₁ (x₁ : MedianCubeSpace C₁) :
          Φ (PaperLib.Metric.MetricGlue.inr hi₁ hj₁ x₁) =
            incl (halfspace_subset C h true) x₁ := by
        dsimp only [Φ]; rw [PaperLib.Metric.MetricGlue.lift_inr]
      have hΦ_lip : ∀ p q : G₂, dist (Φ p) (Φ q) ≤ dist p q :=
        PaperLib.Metric.MetricGlue.dist_lift_le hi₁ hj₁ _ hΦ₁_lip
          (dist_incl_le (halfspace_subset C h true))
      let Ψ (x : MedianCubeSpace C) : G₂ :=
        @dite _ (x.coord h = 0) (Classical.propDecidable _)
          (fun hx0 ↦ PaperLib.Metric.MetricGlue.inl hi₁ hj₁
            (PaperLib.Metric.MetricGlue.inl hi₀ hj₀
              (ofRoundingsMem x fun r h0 h1 ↦ ⟨x.rounding_mem r h0 h1, h0 h hx0⟩)))
          (fun hx0 ↦ @dite _ (x.coord h = 1) (Classical.propDecidable _)
            (fun hx1 ↦ PaperLib.Metric.MetricGlue.inr hi₁ hj₁
              (ofRoundingsMem x fun r h0 h1 ↦ ⟨x.rounding_mem r h0 h1, h1 h hx1⟩))
            (fun hx1 ↦ PaperLib.Metric.MetricGlue.inl hi₁ hj₁
              (PaperLib.Metric.MetricGlue.inr hi₀ hj₀
                (_root_.WithLp.toLp 2 (zeroAt h x fun r hr0 hr1 ↦
                  zeroAt_mem_of_inSameCube (inSameCube_refl x) (fun hc ↦ hx0 hc.1)
                    (fun hc ↦ hx1 hc.1) r (fun k hk _ ↦ hr0 k hk) (fun k hk _ ↦ hr1 k hk),
                  ⟨x.coord h, x.coord_mem_Icc h⟩)))))
      have hΦΨ : ∀ x : MedianCubeSpace C, Φ (Ψ x) = x := fun x ↦ by
        ext k; dsimp only [Ψ]
        by_cases hx0 : x.coord h = 0
        · rw [dite_eq_left hx0, hΦ_l₀]; rfl
        · rw [dite_eq_right hx0]
          by_cases hx1 : x.coord h = 1
          · rw [dite_eq_left hx1, hΦ_r₁]; rfl
          · rw [dite_eq_right hx1, hΦ_mid]
            by_cases hk : k = h
            · subst hk; rw [collarMap_coord_self]; rfl
            · rw [collarMap_coord_ne hk]; exact zeroAt_coord_ne hk x _
      have hΨΦ : ∀ p : G₂, Ψ (Φ p) = p := fun p ↦ by
        induction p using PaperLib.Metric.MetricGlue.ind with
        | hl q => induction q using PaperLib.Metric.MetricGlue.ind with
          | hl x₀ =>
            rw [hΦ_l₀]
            have hx0 : (incl (halfspace_subset C h false) x₀).coord h = 0 :=
              coord_eq_const_of_forall (V := C₀) (fun _ hv ↦ hv.2) x₀
            dsimp only [Ψ]; rw [dite_eq_left hx0]; rfl
          | hr ap =>
            rw [hΦ_mid]
            have hcoord : (collarMap h ap).coord h = ap.snd.val := collarMap_coord_self h ap
            dsimp only [Ψ]
            by_cases ht0 : (collarMap h ap).coord h = 0
            · rw [dite_eq_left ht0]
              have hap0 : ap.snd = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (hcoord.symm.trans ht0)
              have hpt : ofRoundingsMem (C := C₀) (collarMap h ap)
                  (fun r h0 h1 ↦ ⟨(collarMap h ap).rounding_mem r h0 h1, h0 h ht0⟩) =
                  i₀ ap.fst := by
                ext k; change (collarMap h ap).coord k = ap.fst.coord k
                by_cases hk : k = h
                · subst hk; rw [collarMap_coord_self, hcoord.symm.trans ht0]
                  exact (coord_eq_const_of_forall (V := A) (fun _ hv ↦ hv.2.1) ap.fst).symm
                · exact collarMap_coord_ne hk ap
              rw [hpt, PaperLib.Metric.MetricGlue.inl_map_eq_inr_map hi₀ hj₀ ap.fst]
              dsimp only [j₀]; congr 1; congr 1
              exact _root_.WithLp.ofLp_injective 2 (Prod.ext rfl hap0.symm)
            · rw [dite_eq_right ht0]
              by_cases ht1 : (collarMap h ap).coord h = 1
              · rw [dite_eq_left ht1]
                have hap1 : ap.snd = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (hcoord.symm.trans ht1)
                have hpt : ofRoundingsMem (C := C₁) (collarMap h ap)
                    (fun r h0 h1 ↦ ⟨(collarMap h ap).rounding_mem r h0 h1, h1 h ht1⟩) =
                    j₁ ap.fst := by
                  ext k; by_cases hk : k = h
                  · subst hk
                    change (collarMap k ap).coord k =
                      @ite _ (k = k) (Classical.propDecidable _) 1 (ap.fst.coord k)
                    rw [collarMap_coord_self, ite_eq_left rfl, hcoord.symm.trans ht1]
                  · change (collarMap h ap).coord k =
                      @ite _ (k = h) (Classical.propDecidable _) 1 (ap.fst.coord k)
                    rw [collarMap_coord_ne hk, ite_eq_right hk]
                rw [hpt, ← PaperLib.Metric.MetricGlue.inl_map_eq_inr_map hi₁ hj₁ ap.fst]
                dsimp only [i₁]; congr 1; congr 1
                exact _root_.WithLp.ofLp_injective 2 (Prod.ext rfl hap1.symm)
              · rw [dite_eq_right ht1]
                congr 1; congr 1; apply _root_.WithLp.ofLp_injective 2
                refine Prod.ext ?_ (Subtype.ext hcoord)
                ext k; by_cases hk : k = h
                · subst hk; rw [zeroAt_coord_self]
                  exact (coord_eq_const_of_forall (V := A) (fun _ hv ↦ hv.2.1) ap.fst).symm
                · rw [zeroAt_coord_ne hk, collarMap_coord_ne hk]; rfl
        | hr x₁ =>
          rw [hΦ_r₁]
          have hx1 : (incl (halfspace_subset C h true) x₁).coord h = 1 :=
            coord_eq_const_of_forall (V := C₁) (fun _ hv ↦ hv.2) x₁
          dsimp only [Ψ]
          rw [dite_eq_right (by linarith : (incl (halfspace_subset C h true) x₁).coord h ≠ 0),
            dite_eq_left hx1]; rfl
      have hΨ_step : ∀ {x y : MedianCubeSpace C}, InSameCube x y →
          dist (Ψ x) (Ψ y) ≤ l2Dist x y := by
        intro x y hxy
        by_cases h00 : x.coord h = 0 ∧ y.coord h = 0
        · dsimp only [Ψ]; rw [dite_eq_left h00.1, dite_eq_left h00.2,
            PaperLib.Metric.MetricGlue.dist_inl_inl, PaperLib.Metric.MetricGlue.dist_inl_inl]
          have hsc : InSameCube
              (ofRoundingsMem (C := C₀) x (fun r h0 h1 ↦ ⟨x.rounding_mem r h0 h1, h0 h h00.1⟩))
              (ofRoundingsMem (C := C₀) y (fun r h0 h1 ↦ ⟨y.rounding_mem r h0 h1, h0 h h00.2⟩)) :=
            fun r hr0 hr1 ↦ ⟨hxy r hr0 hr1, hr0 h h00.1 h00.2⟩
          rw [dist_eq_l2Dist_of_inSameCube hsc]; exact le_rfl
        · by_cases h11 : x.coord h = 1 ∧ y.coord h = 1
          · dsimp only [Ψ]
            rw [dite_eq_right (by linarith [h11.1]), dite_eq_left h11.1,
              dite_eq_right (by linarith [h11.2]), dite_eq_left h11.2,
              PaperLib.Metric.MetricGlue.dist_inr_inr]
            have hsc : InSameCube
                (ofRoundingsMem (C := C₁) x (fun r h0 h1 ↦ ⟨x.rounding_mem r h0 h1, h1 h h11.1⟩))
                (ofRoundingsMem (C := C₁) y
                  (fun r h0 h1 ↦ ⟨y.rounding_mem r h0 h1, h1 h h11.2⟩)) :=
              fun r hr0 hr1 ↦ ⟨hxy r hr0 hr1, hr1 h h11.1 h11.2⟩
            rw [dist_eq_l2Dist_of_inSameCube hsc]; exact le_rfl
          · let ax := zeroAt h x fun r hr0 hr1 ↦
              zeroAt_mem_of_inSameCube hxy h00 h11 r (fun k hk _ ↦ hr0 k hk) (fun k hk _ ↦ hr1 k hk)
            let ay := zeroAt h y fun r hr0 hr1 ↦
              zeroAt_mem_of_inSameCube hxy h00 h11 r (fun k _ hk ↦ hr0 k hk) (fun k _ hk ↦ hr1 k hk)
            let px : _root_.WithLp 2 (MedianCubeSpace A × Set.Icc (0 : ℝ) 1) :=
              _root_.WithLp.toLp 2 (ax, ⟨x.coord h, x.coord_mem_Icc h⟩)
            let py : _root_.WithLp 2 (MedianCubeSpace A × Set.Icc (0 : ℝ) 1) :=
              _root_.WithLp.toLp 2 (ay, ⟨y.coord h, y.coord_mem_Icc h⟩)
            have hcolx : collarMap h px = x := by
              ext k; by_cases hk : k = h
              · subst hk; rw [collarMap_coord_self]; rfl
              · rw [collarMap_coord_ne hk]; exact zeroAt_coord_ne hk x _
            have hcoly : collarMap h py = y := by
              ext k; by_cases hk : k = h
              · subst hk; rw [collarMap_coord_self]; rfl
              · rw [collarMap_coord_ne hk]; exact zeroAt_coord_ne hk y _
            have hΨx : Ψ x =
                PaperLib.Metric.MetricGlue.inl hi₁ hj₁
                  (PaperLib.Metric.MetricGlue.inr hi₀ hj₀ px) := by
              rw [← hcolx, ← hΦ_mid, hΨΦ]
            have hΨy : Ψ y =
                PaperLib.Metric.MetricGlue.inl hi₁ hj₁
                  (PaperLib.Metric.MetricGlue.inr hi₀ hj₀ py) := by
              rw [← hcoly, ← hΦ_mid, hΨΦ]
            have hscA : InSameCube ax ay := fun r hr0 hr1 ↦
              zeroAt_mem_of_inSameCube hxy h00 h11 r hr0 hr1
            rw [hΨx, hΨy, PaperLib.Metric.MetricGlue.dist_inl_inl,
              PaperLib.Metric.MetricGlue.dist_inr_inr]
            have hsq : dist px py ^ 2 = l2Dist x y ^ 2 := by
              rw [PaperLib.WithLp.prod_dist_sq_eq]
              have hfst : dist px.fst py.fst = l2Dist ax ay := dist_eq_l2Dist_of_inSameCube hscA
              have hsnd : dist px.snd py.snd ^ 2 = (x.coord h - y.coord h) ^ 2 := by
                rw [Subtype.dist_eq, Real.dist_eq, sq_abs]; rfl
              rw [hfst, hsnd, ← l2Dist_collarMap_sq h ax ay ⟨x.coord h, x.coord_mem_Icc h⟩
                ⟨y.coord h, y.coord_mem_Icc h⟩, hcolx, hcoly]
            nlinarith [dist_nonneg (x := px) (y := py), l2Dist_nonneg x y]
      have hΨ_lip : ∀ x y : MedianCubeSpace C, dist (Ψ x) (Ψ y) ≤ dist x y := fun x y ↦ by
        refine le_dist_of_forall_chainLength fun l hl ↦ ?_
        induction l generalizing x with
        | nil => exact hΨ_step hl
        | cons z _ ih =>
          exact (dist_triangle (Ψ x) (Ψ z) (Ψ y)).trans (add_le_add (hΨ_step hl.1) (ih z hl.2))
      let eG : G₂ ≃ᵢ MedianCubeSpace C :=
        ⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, Isometry.of_dist_eq fun p q ↦
          le_antisymm (hΦ_lip p q) (by simpa only [hΨΦ] using hΨ_lip (Φ p) (Φ q))⟩
      exact ⟨eG.toHomeomorph.compactSpace, PaperLib.Metric.isCATZeroSpace_of_isometryEquiv eG⟩

/-- The piecewise-Euclidean cube realization of any finite median cube set is compact. -/
theorem compactSpace_of_finite {C : Set (H → Bool)} [IsMedianCubeSet C] (hC : C.Finite) :
    CompactSpace (MedianCubeSpace C) :=
  (finite_compact_and_catZero _ C hC rfl).1

/-- The piecewise-Euclidean cube realization of any finite median cube set is $\mathrm{CAT}(0)$. -/
theorem isCATZeroSpace_of_finite {C : Set (H → Bool)} [IsMedianCubeSet C] (hC : C.Finite) :
    TauCeti.IsCATZeroSpace (MedianCubeSpace C) :=
  (finite_compact_and_catZero _ C hC rfl).2

end FiniteInduction

/-! ### Global $\mathrm{CAT}(0)$ theorem for arbitrary (possibly infinite) median cube sets -/

section GlobalCATZero
universe u
variable {H : Type u} {V : Set (H → Bool)}

private lemma rounding_mem_hull (x : MedianCubeSpace V) {F : Set (H → Bool)}
    (hfl : x.floor ∈ F) (hce : x.ceil ∈ F) (r : H → Bool)
    (h0 : ∀ h, x.coord h = 0 → r h = false) (h1 : ∀ h, x.coord h = 1 → r h = true) :
    r ∈ hull V F := by
  refine ⟨x.rounding_mem r h0 h1, ⟨x.floor, hfl⟩, fun h hconst u hu ↦ ?_⟩
  cases huh : u h
  · exact h0 h (ceil_eq_false_iff.1 ((hconst x.ceil hce u hu).trans huh))
  · exact h1 h (floor_eq_true_iff.1 ((hconst x.floor hfl u hu).trans huh))

/-- Every median cube realization `MedianCubeSpace V` (finite or infinite) is a geodesic space. -/
instance instIsGeodesicSpace [IsMedianCubeSet V] :
    TauCeti.IsGeodesicSpace (MedianCubeSpace V) where
  exists_isGeodesicSegment x y := by
    let F : Set (H → Bool) := {x.floor, x.ceil, y.floor, y.ceil}
    have hFV : F ⊆ V := by
      rintro v (rfl | rfl | rfl | rfl)
      · exact x.floor_mem
      · exact x.ceil_mem
      · exact y.floor_mem
      · exact y.ceil_mem
    have hF_fin : F.Finite := by simp [F]
    let C := hull V F
    have hC_med : IsMedianCubeSet C := IsMedianCubeSet.hull F
    have hC_fin : C.Finite := finite_hull hFV hF_fin
    have hC_ne : C.Nonempty := ⟨x.floor, subset_hull hFV (by simp [F])⟩
    have hC_cat : TauCeti.IsCATZeroSpace (MedianCubeSpace C) := isCATZeroSpace_of_finite hC_fin
    have hiso : Isometry (incl (hull_subset V F)) :=
      isometry_incl (hull_subset V F) hC_fin hC_ne (isConvexIn_hull V F)
    let xC : MedianCubeSpace C :=
      ofRoundingsMem x (rounding_mem_hull x (by simp [F]) (by simp [F]))
    let yC : MedianCubeSpace C :=
      ofRoundingsMem y (rounding_mem_hull y (by simp [F]) (by simp [F]))
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment xC yC
    exact ⟨incl (hull_subset V F) ∘ γ, hγ.comp_isometry hiso⟩

/-- **Global $\mathrm{CAT}(0)$ theorem for median cube completions.** For any median cube set
`V ⊆ {false, true} ^ H` (finite or infinite), the piecewise-Euclidean cube realization
`MedianCubeSpace V` is a $\mathrm{CAT}(0)$ metric space. -/
instance instIsCATZeroSpace [IsMedianCubeSet V] :
    TauCeti.IsCATZeroSpace (MedianCubeSpace V) where
  toIsGeodesicSpace := inferInstance
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    let F : Set (H → Bool) := {x.floor, x.ceil, y.floor, y.ceil, m.floor, m.ceil, z.floor, z.ceil}
    have hFV : F ⊆ V := by
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact x.floor_mem
      · exact x.ceil_mem
      · exact y.floor_mem
      · exact y.ceil_mem
      · exact m.floor_mem
      · exact m.ceil_mem
      · exact z.floor_mem
      · exact z.ceil_mem
    have hF_fin : F.Finite := by simp [F]
    let C := hull V F
    have hC_med : IsMedianCubeSet C := IsMedianCubeSet.hull F
    have hC_fin : C.Finite := finite_hull hFV hF_fin
    have hC_ne : C.Nonempty := ⟨x.floor, subset_hull hFV (by simp [F])⟩
    have hC_cat : TauCeti.IsCATZeroSpace (MedianCubeSpace C) := isCATZeroSpace_of_finite hC_fin
    have hiso : Isometry (incl (hull_subset V F)) :=
      isometry_incl (hull_subset V F) hC_fin hC_ne (isConvexIn_hull V F)
    let xC : MedianCubeSpace C :=
      ofRoundingsMem x (rounding_mem_hull x (by simp [F]) (by simp [F]))
    let yC : MedianCubeSpace C :=
      ofRoundingsMem y (rounding_mem_hull y (by simp [F]) (by simp [F]))
    let mC : MedianCubeSpace C :=
      ofRoundingsMem m (rounding_mem_hull m (by simp [F]) (by simp [F]))
    let zC : MedianCubeSpace C :=
      ofRoundingsMem z (rounding_mem_hull z (by simp [F]) (by simp [F]))
    have hxC : incl (hull_subset V F) xC = x := rfl
    have hyC : incl (hull_subset V F) yC = y := rfl
    have hmC : incl (hull_subset V F) mC = m := rfl
    have hzC : incl (hull_subset V F) zC = z := rfl
    have hdist (a b : MedianCubeSpace C) :
        dist a b = dist (incl (hull_subset V F) a) (incl (hull_subset V F) b) :=
      (hiso.dist_eq a b).symm
    have hx' : dist xC mC = dist xC yC / 2 := by rw [hdist, hdist, hxC, hmC, hyC]; exact hx
    have hy' : dist mC yC = dist xC yC / 2 := by rw [hdist, hdist, hmC, hyC, hxC]; exact hy
    have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx' hy' zC
    rwa [hdist zC mC, hdist zC xC, hdist zC yC, hdist xC yC, hxC, hyC, hmC, hzC] at hcn

end GlobalCATZero

end MedianCubeSpace

/-! ### Local finiteness and `ProperSpace` -/

/-- A hypercube vertex subset `V ⊆ {false, true} ^ H` is locally finite if every vertex in `V`
admits only finitely many single-coordinate flips remaining in `V`. -/
class IsLocallyFiniteCubeSet {H : Type*} (V : Set (H → Bool)) : Prop where
  /-- Every vertex in `V` has finite degree in the $1$-skeleton. -/
  finite_flip_mem : ∀ ⦃v : H → Bool⦄, v ∈ V → {h : H | flipCoord v h ∈ V}.Finite

theorem isLocallyFiniteCubeSet_iff {H : Type*} {V : Set (H → Bool)} :
    IsLocallyFiniteCubeSet V ↔ ∀ ⦃v : H → Bool⦄, v ∈ V → {h : H | flipCoord v h ∈ V}.Finite :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

namespace MedianCubeSpace

section Proper
universe u
variable {H : Type u} {V : Set (H → Bool)}

/-- Nearest-vertex rounding `x.round h = true ↔ 1 / 2 ≤ x.coord h`. -/
@[expose] noncomputable def round (x : MedianCubeSpace V) : H → Bool :=
  fun h ↦ @decide ((1 : ℝ) / 2 ≤ x.coord h) (Classical.propDecidable _)

lemma round_def (x : MedianCubeSpace V) :
    x.round = fun h ↦ @decide ((1 : ℝ) / 2 ≤ x.coord h) (Classical.propDecidable _) := rfl

@[simp] theorem round_eq_true_iff {x : MedianCubeSpace V} {h : H} :
    x.round h = true ↔ (1 : ℝ) / 2 ≤ x.coord h := by simp [round_def]

@[simp] theorem round_eq_false_iff {x : MedianCubeSpace V} {h : H} :
    x.round h = false ↔ x.coord h < (1 : ℝ) / 2 := by simp [round_def]

theorem round_mem (x : MedianCubeSpace V) : x.round ∈ V :=
  x.rounding_mem x.round (fun _ h0 ↦ by rw [round_eq_false_iff, h0]; norm_num)
    (fun _ h1 ↦ by rw [round_eq_true_iff, h1]; norm_num)

/-- Vertices of `V` lying in the closed star of a vertex `u`: they agree with `u` on every
coordinate `h` where `flipCoord u h ∉ V`. -/
@[expose] def starVerts (V : Set (H → Bool)) (u : H → Bool) : Set (H → Bool) :=
  {v ∈ V | ∀ h : H, flipCoord u h ∉ V → v h = u h}

lemma starVerts_def (V : Set (H → Bool)) (u : H → Bool) :
    starVerts V u = {v ∈ V | ∀ h : H, flipCoord u h ∉ V → v h = u h} := rfl

theorem starVerts_subset (V : Set (H → Bool)) (u : H → Bool) : starVerts V u ⊆ V := fun _ hv ↦ hv.1

theorem self_mem_starVerts {u : H → Bool} (hu : u ∈ V) : u ∈ starVerts V u := ⟨hu, fun _ _ ↦ rfl⟩

theorem finite_starVerts [IsLocallyFiniteCubeSet V] {u : H → Bool} (hu : u ∈ V) :
    (starVerts V u).Finite := by
  let S : Set H := {h : H | flipCoord u h ∈ V}
  have : Finite S := (IsLocallyFiniteCubeSet.finite_flip_mem hu).to_subtype
  refine Set.Finite.of_finite_image (f := fun (v : H → Bool) (h : S) ↦ v h.val) (Set.toFinite _) ?_
  intro v₁ hv₁ v₂ hv₂ heq; ext h
  by_cases hh : h ∈ S
  · exact congrFun heq ⟨h, hh⟩
  · rw [hv₁.2 h hh, hv₂.2 h hh]

theorem rounding_mem_starVerts_of_rounding {x : MedianCubeSpace V} {u r : H → Bool}
    (hu0 : ∀ h, x.coord h = 0 → u h = false) (hu1 : ∀ h, x.coord h = 1 → u h = true)
    (hr0 : ∀ h, x.coord h = 0 → r h = false) (hr1 : ∀ h, x.coord h = 1 → r h = true) :
    r ∈ starVerts V u := by
  refine ⟨x.rounding_mem r hr0 hr1, fun h hnot ↦ ?_⟩
  by_contra hne
  apply hnot
  refine x.rounding_mem (flipCoord u h) (fun k hk0 ↦ ?_) (fun k hk1 ↦ ?_)
  · by_cases hkh : k = h
    · subst hkh; exact absurd ((hr0 k hk0).trans (hu0 k hk0).symm) hne
    · rw [flipCoord_ne _ hkh]; exact hu0 k hk0
  · by_cases hkh : k = h
    · subst hkh; exact absurd ((hr1 k hk1).trans (hu1 k hk1).symm) hne
    · rw [flipCoord_ne _ hkh]; exact hu1 k hk1

private def starBall (V F : Set (H → Bool)) : ℕ → Set (H → Bool)
  | 0 => F
  | n + 1 => ⋃ u ∈ starBall V F n, starVerts V u

private lemma starBall_subset (F : Set (H → Bool)) (hFV : F ⊆ V) :
    ∀ n, starBall V F n ⊆ V
  | 0 => hFV
  | _ + 1 => fun _ hv ↦ let ⟨_, _, hw⟩ := mem_iUnion₂.1 hv; hw.1

private lemma finite_starBall [IsLocallyFiniteCubeSet V] (F : Set (H → Bool))
    (hFV : F ⊆ V) (hF : F.Finite) : ∀ n, (starBall V F n).Finite
  | 0 => hF
  | n + 1 => (finite_starBall F hFV hF n).biUnion fun _ hu ↦
      finite_starVerts (starBall_subset F hFV n hu)

private lemma round_mem_starVerts_of_dist_le [IsMedianCubeSet V] {p q : MedianCubeSpace V}
    (hd : dist p q ≤ 1 / 4) : q.round ∈ starVerts V p.round :=
  rounding_mem_starVerts_of_rounding (x := q)
    (fun h hq0 ↦ round_eq_false_iff.2 (by
      have := abs_sub_le_dist p q h; rw [hq0, sub_zero] at this
      linarith [(abs_le.1 this).2]))
    (fun h hq1 ↦ round_eq_true_iff.2 (by
      have := abs_sub_le_dist p q h; rw [hq1] at this
      linarith [(abs_le.1 this).1]))
    (fun _ hq0 ↦ round_eq_false_iff.2 (by rw [hq0]; norm_num))
    (fun _ hq1 ↦ round_eq_true_iff.2 (by rw [hq1]; norm_num))

/-- Every bounded subset of a locally finite median cube realization is contained in the image of a
finite convex subcomplex. -/
theorem exists_finite_hull_covering_closedBall [IsMedianCubeSet V] [IsLocallyFiniteCubeSet V]
    (x₀ : MedianCubeSpace V) (R : ℝ) :
    ∃ F : Set (H → Bool), F ⊆ V ∧ F.Finite ∧ F.Nonempty ∧
      _root_.Metric.closedBall x₀ R ⊆ Set.range (incl (hull_subset V F)) := by
  let N : ℕ := Nat.ceil (4 * max R 0) + 1
  have hNpos : (0 : ℝ) < N := by positivity
  have hRN : R / N ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
    have hceil : 4 * max R 0 ≤ Nat.ceil (4 * max R 0) := Nat.le_ceil _
    have hR : R ≤ max R 0 := le_max_left R 0
    have hcast : (N : ℝ) = (Nat.ceil (4 * max R 0) : ℝ) + 1 := by simp [N]
    linarith
  let F := starBall V {x₀.round} (N + 1)
  have hF_sub : F ⊆ V := starBall_subset {x₀.round} (singleton_subset_iff.2 x₀.round_mem) (N + 1)
  have hF_fin : F.Finite :=
    finite_starBall {x₀.round} (singleton_subset_iff.2 x₀.round_mem)
      (Set.finite_singleton _) (N + 1)
  have hsub_step : ∀ n, starBall V {x₀.round} n ⊆ starBall V {x₀.round} (n + 1) := fun n u hu ↦
    mem_biUnion hu (self_mem_starVerts
      (starBall_subset _ (singleton_subset_iff.2 x₀.round_mem) n hu))
  have hF_ne : F.Nonempty := by
    have hmono : ∀ n, x₀.round ∈ starBall V {x₀.round} n := by
      intro n; induction n with
      | zero => exact mem_singleton _
      | succ k ih => exact hsub_step k ih
    exact ⟨x₀.round, hmono (N + 1)⟩
  refine ⟨F, hF_sub, hF_fin, hF_ne, fun y hy ↦ ?_⟩
  rw [_root_.Metric.mem_closedBall, dist_comm] at hy
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ y
  have hind : ∀ k : ℕ, k ≤ N → (γ ((k : ℝ) / N)).round ∈ starBall V {x₀.round} k := by
    intro k; induction k with
    | zero => intro _; simp [starBall, hγ.source]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have h1 : (m : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).2 (Nat.cast_le.2 hm_le)⟩
      have h2 : ((m + 1 : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).2 (Nat.cast_le.2 hm)⟩
      have hstep : dist (γ ((m : ℝ) / N)) (γ (((m + 1 : ℕ) : ℝ) / N)) ≤ 1 / 4 := by
        rw [hγ.dist_eq _ h1 _ h2]
        have hsub : (m : ℝ) / (N : ℝ) - ((m + 1 : ℕ) : ℝ) / (N : ℝ) = -1 / (N : ℝ) := by
          push_cast; ring
        rw [hsub, abs_div, abs_neg, abs_one, abs_of_pos hNpos, one_div_mul_eq_div]
        exact (div_le_div_of_nonneg_right hy hNpos.le).trans hRN
      exact mem_biUnion (ih hm_le) (round_mem_starVerts_of_dist_le hstep)
  have hy_round : y.round ∈ starBall V {x₀.round} N := by
    have h := hind N le_rfl
    rwa [div_self hNpos.ne', hγ.target] at h
  refine ⟨ofRoundingsMem y fun r hr0 hr1 ↦ subset_hull hF_sub ?_, rfl⟩
  exact mem_biUnion hy_round (rounding_mem_starVerts_of_rounding (x := y)
    (fun _ h0 ↦ round_eq_false_iff.2 (by rw [h0]; norm_num))
    (fun _ h1 ↦ round_eq_true_iff.2 (by rw [h1]; norm_num)) hr0 hr1)

/-- Every locally finite median cube realization is a proper metric space. -/
instance instProperSpace [IsMedianCubeSet V] [IsLocallyFiniteCubeSet V] :
    ProperSpace (MedianCubeSpace V) where
  isCompact_closedBall x₀ R := by
    obtain ⟨F, hFV, hF_fin, hF_ne, hcov⟩ := exists_finite_hull_covering_closedBall x₀ R
    have hC_med : IsMedianCubeSet (hull V F) := IsMedianCubeSet.hull F
    have hC_fin : (hull V F).Finite := finite_hull hFV hF_fin
    have hC_ne : (hull V F).Nonempty := hF_ne.mono (subset_hull hFV)
    have hcomp : CompactSpace (MedianCubeSpace (hull V F)) := compactSpace_of_finite hC_fin
    have hiso : Isometry (incl (hull_subset V F)) :=
      isometry_incl (hull_subset V F) hC_fin hC_ne (isConvexIn_hull V F)
    exact (isCompact_range hiso.continuous).of_isClosed_subset
      _root_.Metric.isClosed_closedBall hcov

end Proper

end MedianCubeSpace

/-! ### Positive and negative witnesses -/

/-- Positive witness: the full $2$-cube `{false, true} ^ Fin 2` is a locally finite median cube set
whose realization is nontrivial and $\mathrm{CAT}(0)$. -/
theorem isMedianCubeSet_univ_fin_two :
    IsMedianCubeSet (Set.univ : Set (Fin 2 → Bool)) ∧
      IsLocallyFiniteCubeSet (Set.univ : Set (Fin 2 → Bool)) ∧
      Nontrivial (MedianCubeSpace (Set.univ : Set (Fin 2 → Bool))) := by
  have hmed : IsMedianCubeSet (Set.univ : Set (Fin 2 → Bool)) :=
    ⟨Subcube.isMedianClosed_univ, fun _ _ _ _ ↦ Set.toFinite _, fun u v _ _ hne ↦ by
      have hex : ∃ i : Fin 2, u i ≠ v i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, hi, mem_univ _⟩⟩
  have hloc : IsLocallyFiniteCubeSet (Set.univ : Set (Fin 2 → Bool)) :=
    ⟨fun _ _ ↦ Set.toFinite _⟩
  refine ⟨hmed, hloc, ⟨⟨MedianCubeSpace.vertex (v := fun _ ↦ false) (mem_univ _),
    MedianCubeSpace.vertex (v := fun _ ↦ true) (mem_univ _), fun heq ↦ ?_⟩⟩⟩
  have hc := congrArg (fun x : MedianCubeSpace (Set.univ : Set (Fin 2 → Bool)) ↦ x.coord 0) heq
  simp at hc

/-- Negative witness: the antipodal pair `{00, 11} ⊆ {false, true} ^ Fin 2` is median-closed yet
fails `IsMedianCubeSet` (no single-coordinate flip moves between antipodal corners). -/
theorem not_isMedianCubeSet_antipodal_fin_two :
    Subcube.IsMedianClosed ({fun _ : Fin 2 ↦ false, fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) ∧
      ¬ IsMedianCubeSet ({fun _ : Fin 2 ↦ false, fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) := by
  refine ⟨fun u v w hu hv hw ↦ ?_, fun hmed ↦ ?_⟩
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp
  · have hne : (fun _ : Fin 2 ↦ false) ≠ (fun _ : Fin 2 ↦ true) := fun h ↦ by
      have := congrFun h 0; cases this
    obtain ⟨i, _, hmem⟩ := hmed.exists_flip_mem (mem_insert _ _) (mem_insert_of_mem _ rfl) hne
    rcases hmem with h0 | h1
    · have := congrFun h0 i; simp at this
    · have hj : ∃ j : Fin 2, j ≠ i := by
        fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
      obtain ⟨j, hji⟩ := hj
      have := congrFun h1 j; simp [hji] at this

/-- Infinite positive/negative witness: finitely supported Boolean sequences on `ℕ` form an
infinite `IsMedianCubeSet` that is NOT locally finite. -/
theorem isMedianCubeSet_and_not_locallyFinite_finiteSupport_nat :
    IsMedianCubeSet {v : ℕ → Bool | {n : ℕ | v n = true}.Finite} ∧
      ¬ IsLocallyFiniteCubeSet {v : ℕ → Bool | {n : ℕ | v n = true}.Finite} := by
  let V : Set (ℕ → Bool) := {v : ℕ → Bool | {n : ℕ | v n = true}.Finite}
  refine ⟨⟨fun u v w hu hv _ ↦ (hu.union hv).subset fun n hn ↦ ?_,
    fun u v hu hv ↦ (hu.union hv).subset fun n hn ↦ ?_, fun u v hu _ hne ↦ ?_⟩, fun hloc ↦ ?_⟩
  · rw [mem_ofPred_eq, Subcube.median_apply] at hn
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, Bool.not_eq_true] at hnot
    rw [hnot.1, hnot.2, Bool.median3_self_left] at hn; cases hn
  · rw [mem_diffSet_iff] at hn
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, Bool.not_eq_true] at hnot
    exact hn (hnot.1.trans hnot.2.symm)
  · have hex : ∃ n : ℕ, u n ≠ v n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨n, hn⟩ := hex
    refine ⟨n, hn, (hu.union (Set.finite_singleton n)).subset fun k hk ↦ ?_⟩
    by_cases hkn : k = n
    · exact Or.inr hkn
    · rw [mem_ofPred_eq, flipCoord_ne _ hkn] at hk; exact Or.inl hk
  · have hzero : (fun _ : ℕ ↦ false) ∈ V := by simp [V]
    have hfin := hloc.finite_flip_mem hzero
    have huniv : {n : ℕ | flipCoord (fun _ : ℕ ↦ false) n ∈ V} = Set.univ := by
      ext n; simp only [mem_ofPred_eq, mem_univ, iff_true, V]
      refine (Set.finite_singleton n).subset fun k hk ↦ ?_
      by_cases hkn : k = n
      · exact hkn
      · rw [mem_ofPred_eq, flipCoord_ne _ hkn] at hk; cases hk
    rw [huniv] at hfin
    exact Set.infinite_univ hfin

end PaperLib.CubicalComplex
