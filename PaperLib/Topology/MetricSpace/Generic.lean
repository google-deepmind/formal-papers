module

public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# Generic Metric Spaces, Rigidity Invariants, and Metrically Convex Transformations

This module develops the intrinsic metric rigidity invariants of pseudometric and metric spaces
— the separation radius `Metric.sepRadius`, triangle defect `Metric.triangleDefect`, and
automorphism distortion `Metric.autDistortion` — together with the predicate `Metric.IsGeneric`
characterizing metric spaces in general position, their isometric-equivalence invariance, and
positive/negative witnesses. It also formalizes metrically convex functions
`Metric.IsMetricallyConvex`, induced metric spaces `Metric.MetricallyConvexSpace`, the
Gromov–Hausdorff bound `Metric.correspondenceEGHDist_metricallyConvexSpace_le`, additive distance
shifts `Metric.MetricShift`, and $\varepsilon$-ladder approximations `Metric.ladder`.

## Main declarations

- `Metric.sepRadius`, `Metric.triangleDefect`, `Metric.autDistortion`, `Metric.IsGeneric`:
  extended invariants in $[0, \infty]$ and genericity predicate, with universal lower-bound
  characterizations (`Metric.le_sepRadius_iff`, `Metric.le_triangleDefect_iff`,
  `Metric.le_autDistortion_iff`), subsingleton/pair behavior, and isometric-equivalence invariance
  (`IsometryEquiv.sepRadius_eq`, `IsometryEquiv.triangleDefect_eq`,
  `IsometryEquiv.autDistortion_eq`, `IsometryEquiv.isGeneric_iff`).
- `Metric.ScaleneTriple`, `Metric.sepRadius_scaleneTriple`, `Metric.triangleDefect_scaleneTriple`,
  `Metric.autDistortion_scaleneTriple`, `Metric.isGeneric_scaleneTriple`,
  `Metric.sepRadius_Icc_zero_one`, `Metric.triangleDefect_Icc_zero_one`,
  `Metric.not_isGeneric_Icc_zero_one`, `Metric.TwoPointDiscrete`,
  `Metric.sepRadius_twoPointDiscrete`, `Metric.triangleDefect_twoPointDiscrete`,
  `Metric.autDistortion_twoPointDiscrete`, `Metric.not_isGeneric_twoPointDiscrete`: explicit
  positive and negative genericity witnesses with exact invariant evaluations.
- `Metric.IsMetricallyConvex`, `Metric.MetricallyConvexSpace`, `Metric.metricDistRange`,
  `Metric.correspondenceEGHDist_metricallyConvexSpace_le`: metrically convex functions, induced
  metric spaces, and correspondence Gromov–Hausdorff distance bounds.
- `Metric.shiftFun`, `Metric.MetricShift`, `Metric.sepRadius_metricShift`,
  `Metric.triangleDefect_metricShift`, `Metric.autDistortion_metricShift`,
  `Metric.correspondenceEGHDist_metricShift_le`: additive distance shifts $X + c$ ($c > 0$).
- `Metric.ladder`, `Metric.isMetricallyConvex_ladder`, `Metric.edist_ladder_le`,
  `Metric.correspondenceEGHDist_metricallyConvexSpace_ladder_le`: $\varepsilon$-ladder functions and
  quantitative Gromov–Hausdorff bounds.

## References

* Vikhrov A. Anton, *Density of generic metric spaces in the Gromov--Hausdorff class*,
  arXiv:2302.12865 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Metric

section RigidityInvariants

variable (X : Type*) [PseudoMetricSpace X]

/-- Separation radius $\mathrm{s}(X) \in [0, \infty]$ of a pseudometric space `X`, defined as
the infimum of extended distances between distinct points of `X`. -/
noncomputable def sepRadius : ℝ≥0∞ :=
  ⨅ (x : X) (y : X) (_ : x ≠ y), edist x y

/-- Equational unfolding of `Metric.sepRadius`. -/
theorem sepRadius_def :
    sepRadius X = ⨅ (x : X) (y : X) (_ : x ≠ y), edist x y := rfl

/-- Triangle defect $\mathrm{t}(X) \in [0, \infty]$ of a pseudometric space `X`, defined as the
infimum of $\mathrm{edist}(x, y) + \mathrm{edist}(y, z) - \mathrm{edist}(x, z)$ over pairwise
distinct triples `(x, y, z)`. -/
noncomputable def triangleDefect : ℝ≥0∞ :=
  ⨅ (x : X) (y : X) (z : X) (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z),
    edist x y + edist y z - edist x z

/-- Equational unfolding of `Metric.triangleDefect`. -/
theorem triangleDefect_def :
    triangleDefect X =
      ⨅ (x : X) (y : X) (z : X) (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z),
        edist x y + edist y z - edist x z := rfl

/-- Automorphism distortion $\mathrm{e}(X) \in [0, \infty]$ of a pseudometric space `X`, defined
as the infimum of `Metric.mapEDistortion f` over all non-identity bijections `f : Equiv.Perm X`. -/
noncomputable def autDistortion : ℝ≥0∞ :=
  ⨅ (f : Equiv.Perm X) (_ : f ≠ 1), mapEDistortion f

/-- Equational unfolding of `Metric.autDistortion`. -/
theorem autDistortion_def :
    autDistortion X = ⨅ (f : Equiv.Perm X) (_ : f ≠ 1), mapEDistortion f := rfl

/-- A pseudometric space `X` is *generic* (in general position) if its separation radius,
triangle defect, and automorphism distortion are all strictly positive. -/
def IsGeneric : Prop :=
  0 < sepRadius X ∧ 0 < triangleDefect X ∧ 0 < autDistortion X

/-- Equational unfolding of `Metric.IsGeneric`. -/
theorem isGeneric_def :
    IsGeneric X = (0 < sepRadius X ∧ 0 < triangleDefect X ∧ 0 < autDistortion X) := rfl

/-- Logical characterization of `Metric.IsGeneric`. -/
@[simp, grind =]
theorem isGeneric_iff :
    IsGeneric X ↔ 0 < sepRadius X ∧ 0 < triangleDefect X ∧ 0 < autDistortion X := Iff.rfl

variable {X}

/-- Universal lower bound characterization for `Metric.sepRadius`. -/
theorem le_sepRadius_iff {c : ℝ≥0∞} :
    c ≤ sepRadius X ↔ ∀ ⦃x y : X⦄, x ≠ y → c ≤ edist x y := by
  simp only [sepRadius_def, le_iInf_iff]

/-- Every pair of distinct points bounds `Metric.sepRadius X` from above. -/
theorem sepRadius_le_edist {x y : X} (h : x ≠ y) : sepRadius X ≤ edist x y :=
  iInf₂_le_of_le x y (iInf_le _ h)

/-- Universal lower bound characterization for `Metric.triangleDefect`. -/
theorem le_triangleDefect_iff {c : ℝ≥0∞} :
    c ≤ triangleDefect X ↔
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z → c ≤ edist x y + edist y z - edist x z := by
  simp only [triangleDefect_def, le_iInf_iff]

/-- Every pairwise distinct triple bounds `Metric.triangleDefect X` from above. -/
theorem triangleDefect_le {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    triangleDefect X ≤ edist x y + edist y z - edist x z :=
  iInf₂_le_of_le x y (iInf_le_of_le z (iInf_le_of_le hxy (iInf_le_of_le hyz (iInf_le _ hxz))))

/-- Universal lower bound characterization for `Metric.autDistortion`. -/
theorem le_autDistortion_iff {c : ℝ≥0∞} :
    c ≤ autDistortion X ↔ ∀ ⦃f : Equiv.Perm X⦄, f ≠ 1 → c ≤ mapEDistortion f := by
  simp only [autDistortion_def, le_iInf_iff]

/-- Every non-identity self-bijection bounds `Metric.autDistortion X` from above. -/
theorem autDistortion_le_mapEDistortion {f : Equiv.Perm X} (hf : f ≠ 1) :
    autDistortion X ≤ mapEDistortion f :=
  iInf₂_le f hf

/-- On a subsingleton pseudometric space, `sepRadius` equals `⊤`. -/
@[simp]
theorem sepRadius_of_subsingleton [Subsingleton X] : sepRadius X = ⊤ :=
  eq_top_iff.mpr (le_sepRadius_iff.mpr fun x y h ↦ (h (Subsingleton.elim x y)).elim)

/-- On a space with at most two elements, `triangleDefect` equals `⊤`. -/
theorem triangleDefect_of_card_le_two (h : ∀ x y z : X, x = y ∨ y = z ∨ x = z) :
    triangleDefect X = ⊤ := by
  refine eq_top_iff.mpr (le_triangleDefect_iff.mpr fun x y z hxy hyz hxz ↦ ?_)
  rcases h x y z with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact (hyz rfl).elim
  · exact (hxz rfl).elim

/-- On a subsingleton pseudometric space, `triangleDefect` equals `⊤`. -/
@[simp]
theorem triangleDefect_of_subsingleton [Subsingleton X] : triangleDefect X = ⊤ :=
  triangleDefect_of_card_le_two fun x y _ ↦ Or.inl (Subsingleton.elim x y)

/-- On a subsingleton pseudometric space, `autDistortion` equals `⊤`. -/
@[simp]
theorem autDistortion_of_subsingleton [Subsingleton X] : autDistortion X = ⊤ :=
  eq_top_iff.mpr (le_autDistortion_iff.mpr fun f hf ↦ (hf (Subsingleton.elim f 1)).elim)

/-- Every subsingleton pseudometric space is generic. -/
theorem isGeneric_of_subsingleton [Subsingleton X] : IsGeneric X := by
  simp [isGeneric_iff]

private lemma edist_eq_of_edist_le_triangleDefect {a b y : X} (hab : a ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (hle : edist a b ≤ triangleDefect X) :
    edist y a = edist y b := by
  have h1 : edist a b ≤ edist y a + edist a b - edist y b :=
    hle.trans (triangleDefect_le hya hab hyb)
  have h2 : edist a b ≤ edist y b + edist b a - edist y a :=
    hle.trans (triangleDefect_le hyb hab.symm hya)
  have h1' : edist y b ≤ edist y a := by
    refine ENNReal.le_of_add_le_add_right (edist_ne_top a b) ?_
    calc
      edist y b + edist a b = edist a b + edist y b := add_comm _ _
      _ ≤ (edist y a + edist a b - edist y b) + edist y b := by gcongr
      _ = edist y a + edist a b := tsub_add_cancel_of_le (edist_triangle y a b)
  have h2' : edist y a ≤ edist y b := by
    refine ENNReal.le_of_add_le_add_right (edist_ne_top a b) ?_
    calc
      edist y a + edist a b = edist a b + edist y a := add_comm _ _
      _ ≤ (edist y b + edist b a - edist y a) + edist y a := by gcongr
      _ = edist y b + edist b a := tsub_add_cancel_of_le (edist_triangle y b a)
      _ = edist y b + edist a b := by rw [edist_comm b a]
  exact le_antisymm h2' h1'

private lemma edist_swap_eq [DecidableEq X] {a b : X} (hab : a ≠ b)
    (hle : edist a b ≤ triangleDefect X) (x y : X) :
    edist (Equiv.swap a b x) (Equiv.swap a b y) = edist x y := by
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left]
    by_cases hya : y = a
    · simp [hya]
    · by_cases hyb : y = b
      · simp [hyb, edist_comm]
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb, edist_comm b y, edist_comm a y]
        exact (edist_eq_of_edist_le_triangleDefect hab hya hyb hle).symm
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_right]
      by_cases hya : y = a
      · simp [hya, edist_comm]
      · by_cases hyb : y = b
        · simp [hyb]
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb, edist_comm a y, edist_comm b y]
          exact edist_eq_of_edist_le_triangleDefect hab hya hyb hle
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      by_cases hya : y = a
      · rw [hya, Equiv.swap_apply_left]
        exact edist_eq_of_edist_le_triangleDefect hab.symm hxb hxa (edist_comm b a ▸ hle)
      · by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right]
          exact edist_eq_of_edist_le_triangleDefect hab hxa hxb hle
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]

/-- If two distinct points `a ≠ b` satisfy `edist a b ≤ triangleDefect X`, then swapping `a` and
`b` has zero distortion. -/
theorem mapEDistortion_swap_eq_zero_of_edist_le_triangleDefect [DecidableEq X] {a b : X}
    (hab : a ≠ b) (hle : edist a b ≤ triangleDefect X) :
    mapEDistortion (Equiv.swap a b) = 0 := by
  rw [← nonpos_iff_eq_zero, mapEDistortion_le_iff]
  intro x y
  have hdist : dist (Equiv.swap a b x) (Equiv.swap a b y) = dist x y := by
    have hed := edist_swap_eq hab hle x y
    rw [edist_dist, edist_dist] at hed
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp hed
  rw [hdist, edist_self]

/-- Any pseudometric space with `edist a b ≤ triangleDefect X` for some `a ≠ b` has
`autDistortion X = 0` and is therefore not generic. -/
theorem autDistortion_eq_zero_of_edist_le_triangleDefect {a b : X} (hab : a ≠ b)
    (hle : edist a b ≤ triangleDefect X) : autDistortion X = 0 := by
  let _ : DecidableEq X := Classical.decEq X
  have hne : (Equiv.swap a b : Equiv.Perm X) ≠ 1 := by
    intro h
    exact hab.symm (by simpa using Equiv.Perm.congr_fun h a)
  rw [← nonpos_iff_eq_zero]
  exact (autDistortion_le_mapEDistortion hne).trans
    (mapEDistortion_swap_eq_zero_of_edist_le_triangleDefect hab hle).le

end RigidityInvariants

end Metric

namespace IsometryEquiv

section IsometryInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma sepRadius_le_of_isometryEquiv (e : X ≃ᵢ Y) :
    Metric.sepRadius Y ≤ Metric.sepRadius X := by
  rw [Metric.le_sepRadius_iff]
  intro x y hxy
  rw [← e.edist_eq x y]
  exact Metric.sepRadius_le_edist (e.injective.ne hxy)

/-- Isometric equivalences preserve `Metric.sepRadius`. -/
theorem sepRadius_eq (e : X ≃ᵢ Y) : Metric.sepRadius Y = Metric.sepRadius X :=
  le_antisymm (sepRadius_le_of_isometryEquiv e) (sepRadius_le_of_isometryEquiv e.symm)

private lemma triangleDefect_le_of_isometryEquiv (e : X ≃ᵢ Y) :
    Metric.triangleDefect Y ≤ Metric.triangleDefect X := by
  rw [Metric.le_triangleDefect_iff]
  intro x y z hxy hyz hxz
  rw [← e.edist_eq x y, ← e.edist_eq y z, ← e.edist_eq x z]
  exact Metric.triangleDefect_le (e.injective.ne hxy) (e.injective.ne hyz) (e.injective.ne hxz)

/-- Isometric equivalences preserve `Metric.triangleDefect`. -/
theorem triangleDefect_eq (e : X ≃ᵢ Y) :
    Metric.triangleDefect Y = Metric.triangleDefect X :=
  le_antisymm (triangleDefect_le_of_isometryEquiv e) (triangleDefect_le_of_isometryEquiv e.symm)

private lemma mapEDistortion_conj (e : X ≃ᵢ Y) (f : Equiv.Perm X) :
    Metric.mapEDistortion ((e.toEquiv.symm.trans f).trans e.toEquiv) =
      Metric.mapEDistortion f := by
  refine le_antisymm ?_ ?_
  · rw [Metric.mapEDistortion_le_iff]
    intro y y'
    simp only [Equiv.trans_apply, IsometryEquiv.coe_toEquiv, IsometryEquiv.coe_symm_toEquiv,
      e.dist_eq, ← e.symm.dist_eq y y']
    exact Metric.edist_dist_le_mapEDistortion f (e.symm y) (e.symm y')
  · rw [Metric.mapEDistortion_le_iff]
    intro x x'
    have h := Metric.edist_dist_le_mapEDistortion
      ((e.toEquiv.symm.trans f).trans e.toEquiv) (e x) (e x')
    simpa only [Equiv.trans_apply, IsometryEquiv.coe_toEquiv, IsometryEquiv.coe_symm_toEquiv,
      e.symm_apply_apply, e.dist_eq] using h

private lemma autDistortion_le_of_isometryEquiv (e : X ≃ᵢ Y) :
    Metric.autDistortion Y ≤ Metric.autDistortion X := by
  rw [Metric.le_autDistortion_iff]
  intro f hf
  let g : Equiv.Perm Y := (e.toEquiv.symm.trans f).trans e.toEquiv
  have hg : g ≠ 1 := by
    intro h
    apply hf
    ext x
    have hx := Equiv.Perm.congr_fun h (e x)
    simp only [g, Equiv.trans_apply, IsometryEquiv.coe_toEquiv, IsometryEquiv.coe_symm_toEquiv,
      e.symm_apply_apply, Equiv.Perm.one_apply] at hx
    exact e.injective hx
  rw [← mapEDistortion_conj e f]
  exact Metric.autDistortion_le_mapEDistortion hg

/-- Isometric equivalences preserve `Metric.autDistortion`. -/
theorem autDistortion_eq (e : X ≃ᵢ Y) :
    Metric.autDistortion Y = Metric.autDistortion X :=
  le_antisymm (autDistortion_le_of_isometryEquiv e) (autDistortion_le_of_isometryEquiv e.symm)

/-- Isometric equivalences preserve `Metric.IsGeneric`. -/
theorem isGeneric_iff (e : X ≃ᵢ Y) : Metric.IsGeneric Y ↔ Metric.IsGeneric X := by
  rw [Metric.isGeneric_iff, Metric.isGeneric_iff, e.sepRadius_eq, e.triangleDefect_eq,
    e.autDistortion_eq]

end IsometryInvariance

end IsometryEquiv

namespace Metric

section Witnesses

/-- Three-point scalene metric space with pairwise distances `3`, `4`, `5`, serving as a concrete
finite generic metric space. -/
@[ext]
structure ScaleneTriple where
  /-- Coordinate in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Pairwise metric table on `Fin 3` for `Metric.ScaleneTriple`. -/
def scaleneDist : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 3
  | 1, 0 => 3
  | 1, 2 => 4
  | 2, 1 => 4
  | 0, 2 => 5
  | 2, 0 => 5
  | _, _ => 0

/-- Metric space structure on `Metric.ScaleneTriple`. -/
@[instance_reducible]
instance instMetricSpaceScaleneTriple : MetricSpace ScaleneTriple where
  dist x y := scaleneDist x.val y.val
  dist_self := by rintro ⟨i⟩; fin_cases i <;> rfl
  dist_comm := by rintro ⟨i⟩ ⟨j⟩; fin_cases i <;> fin_cases j <;> rfl
  dist_triangle := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [scaleneDist]
  eq_of_dist_eq_zero := by
    rintro ⟨i⟩ ⟨j⟩ h
    fin_cases i <;> fin_cases j <;> simp_all [scaleneDist]

private lemma scaleneTriple_dist_eq (x y : ScaleneTriple) :
    dist x y = scaleneDist x.val y.val := rfl

/-- Separation radius of `Metric.ScaleneTriple` equals `3`. -/
theorem sepRadius_scaleneTriple : sepRadius ScaleneTriple = 3 := by
  refine le_antisymm ?_ (le_sepRadius_iff.mpr ?_)
  · have hne : (⟨0⟩ : ScaleneTriple) ≠ ⟨1⟩ := fun h ↦ absurd (ScaleneTriple.mk.inj h) (by decide)
    refine (sepRadius_le_edist hne).trans_eq ?_
    rw [edist_dist, scaleneTriple_dist_eq]
    simp [scaleneDist]
  · rintro ⟨i⟩ ⟨j⟩ hij
    have hne : i ≠ j := fun h ↦ hij (congrArg ScaleneTriple.mk h)
    rw [edist_dist, scaleneTriple_dist_eq]
    fin_cases i <;> fin_cases j <;> simp_all [scaleneDist] <;> norm_num

/-- Triangle defect of `Metric.ScaleneTriple` equals `2`. -/
theorem triangleDefect_scaleneTriple : triangleDefect ScaleneTriple = 2 := by
  refine le_antisymm ?_ (le_triangleDefect_iff.mpr ?_)
  · have h01 : (⟨0⟩ : ScaleneTriple) ≠ ⟨1⟩ := fun h ↦ absurd (ScaleneTriple.mk.inj h) (by decide)
    have h12 : (⟨1⟩ : ScaleneTriple) ≠ ⟨2⟩ := fun h ↦ absurd (ScaleneTriple.mk.inj h) (by decide)
    have h02 : (⟨0⟩ : ScaleneTriple) ≠ ⟨2⟩ := fun h ↦ absurd (ScaleneTriple.mk.inj h) (by decide)
    refine (triangleDefect_le h01 h12 h02).trans_eq ?_
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_sub _ dist_nonneg, scaleneTriple_dist_eq, scaleneTriple_dist_eq,
      scaleneTriple_dist_eq]
    norm_num [scaleneDist]
  · rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hjk hik
    have h1 : i ≠ j := fun h ↦ hij (congrArg ScaleneTriple.mk h)
    have h2 : j ≠ k := fun h ↦ hjk (congrArg ScaleneTriple.mk h)
    have h3 : i ≠ k := fun h ↦ hik (congrArg ScaleneTriple.mk h)
    have hreal : (2 : ℝ) ≤
        dist (⟨i⟩ : ScaleneTriple) ⟨j⟩ + dist (⟨j⟩ : ScaleneTriple) ⟨k⟩ -
          dist (⟨i⟩ : ScaleneTriple) ⟨k⟩ := by
      rw [scaleneTriple_dist_eq, scaleneTriple_dist_eq, scaleneTriple_dist_eq]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [scaleneDist] <;> norm_num
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (dist (⟨i⟩ : ScaleneTriple) ⟨j⟩ +
            dist (⟨j⟩ : ScaleneTriple) ⟨k⟩ - dist (⟨i⟩ : ScaleneTriple) ⟨k⟩) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = edist (⟨i⟩ : ScaleneTriple) ⟨j⟩ + edist (⟨j⟩ : ScaleneTriple) ⟨k⟩ -
            edist (⟨i⟩ : ScaleneTriple) ⟨k⟩ := by
          rw [ENNReal.ofReal_sub _ dist_nonneg, ENNReal.ofReal_add dist_nonneg dist_nonneg,
            edist_dist, edist_dist, edist_dist]

private def swap01Fin3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | _ => 2

/-- Automorphism distortion of `Metric.ScaleneTriple` equals `1`. -/
theorem autDistortion_scaleneTriple : autDistortion ScaleneTriple = 1 := by
  refine le_antisymm ?_ (le_autDistortion_iff.mpr ?_)
  · let σ : Equiv.Perm ScaleneTriple :=
      { toFun := fun x ↦ ⟨swap01Fin3 x.val⟩
        invFun := fun x ↦ ⟨swap01Fin3 x.val⟩
        left_inv := fun ⟨i⟩ ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨i⟩ ↦ by fin_cases i <;> rfl }
    have hσ : σ ≠ 1 := by
      intro h
      have h0 : σ ⟨0⟩ = ⟨0⟩ := Equiv.Perm.congr_fun h ⟨0⟩
      exact absurd (congrArg ScaleneTriple.val h0) (by decide)
    refine (autDistortion_le_mapEDistortion hσ).trans (mapEDistortion_le_iff.mpr ?_)
    rintro ⟨i⟩ ⟨j⟩
    rw [edist_dist, Real.dist_eq, scaleneTriple_dist_eq, scaleneTriple_dist_eq]
    fin_cases i <;> fin_cases j <;> norm_num [σ, swap01Fin3, scaleneDist]
  · intro f hf
    have hex : ∃ x : ScaleneTriple, f x ≠ x := by
      by_contra! h
      exact hf (Equiv.Perm.ext h)
    obtain ⟨⟨i⟩, hi⟩ := hex
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, (f ⟨i⟩).val = j := ⟨_, rfl⟩
    have hij : i ≠ j := fun h ↦ hi (ScaleneTriple.ext (hj.trans h.symm))
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    obtain ⟨l, hl⟩ : ∃ l : Fin 3, (f ⟨k⟩).val = l := ⟨_, rfl⟩
    have hlj : l ≠ j := fun h ↦ hki (congrArg ScaleneTriple.val
      (f.injective (ScaleneTriple.ext (hl.trans (h.trans hj.symm)))))
    have h1 : (1 : ℝ≥0∞) ≤ edist (dist (⟨i⟩ : ScaleneTriple) ⟨k⟩)
        (dist (f ⟨i⟩) (f ⟨k⟩)) := by
      rw [edist_dist, Real.dist_eq, scaleneTriple_dist_eq, scaleneTriple_dist_eq, hj, hl]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp_all [scaleneDist] <;> norm_num
    exact h1.trans (edist_dist_le_mapEDistortion f ⟨i⟩ ⟨k⟩)

/-- `Metric.ScaleneTriple` has separation radius `3`, triangle defect `2`, and automorphism
distortion `1`, and is therefore generic. -/
theorem isGeneric_scaleneTriple : IsGeneric ScaleneTriple := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sepRadius_scaleneTriple]; norm_num
  · rw [triangleDefect_scaleneTriple]; norm_num
  · rw [autDistortion_scaleneTriple]; norm_num

/-- Separation radius of the compact interval `[0, 1]` equals `0`. -/
theorem sepRadius_Icc_zero_one : sepRadius (Set.Icc (0 : ℝ) 1) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / (n + 1 : ℝ), ⟨by positivity,
    div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hne : x₀ ≠ x₁ := by
    intro h
    have hv : (0 : ℝ) = 1 / (n + 1 : ℝ) := congrArg Subtype.val h
    exact absurd hv (by positivity)
  refine (sepRadius_le_edist hne).trans ?_
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (n + 1 : ℝ)), zero_add]
  exact (ENNReal.ofReal_le_ofReal hn.le).trans_eq ENNReal.ofReal_coe_nnreal

/-- Triangle defect of the compact interval `[0, 1]` equals `0`. -/
theorem triangleDefect_Icc_zero_one : triangleDefect (Set.Icc (0 : ℝ) 1) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let x₂ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have h01 : x₀ ≠ x₁ := fun h ↦ by
    have hv : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h
    linarith
  have h12 : x₁ ≠ x₂ := fun h ↦ by
    have hv : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
    linarith
  have h02 : x₀ ≠ x₂ := fun h ↦ by
    have hv : (0 : ℝ) = 1 := congrArg Subtype.val h
    linarith
  refine (triangleDefect_le h01 h12 h02).trans_eq ?_
  rw [edist_dist, edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The compact interval `[0, 1]` has zero separation radius and is therefore not generic. -/
theorem not_isGeneric_Icc_zero_one : ¬ IsGeneric (Set.Icc (0 : ℝ) 1) := by
  rintro ⟨hs, _, _⟩
  exact hs.ne' sepRadius_Icc_zero_one

/-- Two-point discrete metric space `{0, 1}` with unit distance, serving as a non-generic space
with `sepRadius = 1` and `triangleDefect = ⊤` but `autDistortion = 0`. -/
@[ext]
structure TwoPointDiscrete where
  /-- Boolean coordinate. -/
  val : Bool
  deriving DecidableEq

/-- Metric space structure on `Metric.TwoPointDiscrete`. -/
@[instance_reducible]
instance instMetricSpaceTwoPointDiscrete : MetricSpace TwoPointDiscrete where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

/-- Separation radius of `Metric.TwoPointDiscrete` equals `1`. -/
theorem sepRadius_twoPointDiscrete : sepRadius TwoPointDiscrete = 1 := by
  refine le_antisymm ?_ (le_sepRadius_iff.mpr ?_)
  · have hne : (⟨false⟩ : TwoPointDiscrete) ≠ ⟨true⟩ := fun h ↦
      Bool.false_ne_true (congrArg TwoPointDiscrete.val h)
    refine (sepRadius_le_edist hne).trans_eq ?_
    rw [edist_dist]
    change ENNReal.ofReal (if (⟨false⟩ : TwoPointDiscrete) = ⟨true⟩ then 0 else 1) = 1
    simp [hne]
  · rintro ⟨a⟩ ⟨b⟩ h
    rw [edist_dist]
    change 1 ≤ ENNReal.ofReal (if (⟨a⟩ : TwoPointDiscrete) = ⟨b⟩ then 0 else 1)
    cases a <;> cases b <;> simp at h ⊢

/-- Triangle defect of `Metric.TwoPointDiscrete` equals `⊤`. -/
theorem triangleDefect_twoPointDiscrete : triangleDefect TwoPointDiscrete = ⊤ := by
  refine triangleDefect_of_card_le_two ?_
  rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
  cases x <;> cases y <;> cases z <;> simp

/-- Automorphism distortion of `Metric.TwoPointDiscrete` equals `0`. -/
theorem autDistortion_twoPointDiscrete : autDistortion TwoPointDiscrete = 0 :=
  autDistortion_eq_zero_of_edist_le_triangleDefect
    (a := ⟨false⟩) (b := ⟨true⟩) (fun h ↦ Bool.false_ne_true (congrArg TwoPointDiscrete.val h))
    (triangleDefect_twoPointDiscrete ▸ le_top)

/-- `Metric.TwoPointDiscrete` has zero automorphism distortion and is therefore not generic. -/
theorem not_isGeneric_twoPointDiscrete : ¬ IsGeneric TwoPointDiscrete := by
  rintro ⟨_, _, he⟩
  exact he.ne' autDistortion_twoPointDiscrete

end Witnesses

section MetricallyConvex

/-- A function `f : ℝ≥0 → ℝ≥0` is *metrically convex* if it is non-constant, vanishes at `0`,
and satisfies `f a ≤ f b + f c` whenever `a ≤ b + c`. -/
class IsMetricallyConvex (f : ℝ≥0 → ℝ≥0) : Prop where
  /-- `f` is non-constant on `ℝ≥0`. -/
  nonconst : ¬ ∃ c : ℝ≥0, f = Function.const ℝ≥0 c
  /-- `f` maps `0` to `0`. -/
  map_zero : f 0 = 0
  /-- `f` satisfies the triangle-type inequality `a ≤ b + c → f a ≤ f b + f c`. -/
  triangle : ∀ a b c : ℝ≥0, a ≤ b + c → f a ≤ f b + f c

/-- Equational unfolding of `Metric.IsMetricallyConvex`. -/
theorem isMetricallyConvex_def (f : ℝ≥0 → ℝ≥0) :
    IsMetricallyConvex f =
      ((¬ ∃ c : ℝ≥0, f = Function.const ℝ≥0 c) ∧ f 0 = 0 ∧
        ∀ a b c : ℝ≥0, a ≤ b + c → f a ≤ f b + f c) := by
  refine propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Logical characterization of `Metric.IsMetricallyConvex`. -/
@[simp, grind =]
theorem isMetricallyConvex_iff {f : ℝ≥0 → ℝ≥0} :
    IsMetricallyConvex f ↔
      (¬ ∃ c : ℝ≥0, f = Function.const ℝ≥0 c) ∧ f 0 = 0 ∧
        ∀ a b c : ℝ≥0, a ≤ b + c → f a ≤ f b + f c :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every metrically convex function is monotone (non-decreasing). -/
theorem IsMetricallyConvex.monotone {f : ℝ≥0 → ℝ≥0} (hf : IsMetricallyConvex f) : Monotone f := by
  intro a b hab
  have h := hf.triangle a b 0 (by simpa using hab)
  simpa [hf.map_zero] using h

/-- A metrically convex function vanishes if and only if its argument is `0`. -/
theorem IsMetricallyConvex.eq_zero_iff {f : ℝ≥0 → ℝ≥0} (hf : IsMetricallyConvex f) {a : ℝ≥0} :
    f a = 0 ↔ a = 0 := by
  refine ⟨fun hfa ↦ ?_, fun ha ↦ ha ▸ hf.map_zero⟩
  by_contra ha0
  have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
  have hmul : ∀ n : ℕ, f (n * a) = 0 := by
    intro n
    induction n with
    | zero => simp [hf.map_zero]
    | succ n ih =>
      have hle : f ((n + 1 : ℕ) * a) ≤ f (n * a) + f a := by
        refine hf.triangle _ _ _ ?_
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [ih, hfa, add_zero] at hle
      exact le_antisymm hle bot_le
  have hconst : ∀ x : ℝ≥0, f x = 0 := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt ((x : ℝ) / (a : ℝ))
    have hxa : x ≤ (n : ℝ≥0) * a := by
      exact_mod_cast (div_lt_iff₀ ha_pos).mp hn |>.le
    exact le_antisymm ((hf.monotone hxa).trans_eq (hmul n)) bot_le
  exact hf.nonconst ⟨0, funext hconst⟩

/-- Positivity characterization of a metrically convex function. -/
theorem IsMetricallyConvex.pos_iff {f : ℝ≥0 → ℝ≥0} (hf : IsMetricallyConvex f) {a : ℝ≥0} :
    0 < f a ↔ 0 < a := by
  simp only [pos_iff_ne_zero, ne_eq, hf.eq_zero_iff]

/-- Composition of two metrically convex functions is metrically convex. -/
theorem IsMetricallyConvex.comp {f g : ℝ≥0 → ℝ≥0} (hg : IsMetricallyConvex g)
    (hf : IsMetricallyConvex f) : IsMetricallyConvex (g ∘ f) := by
  refine ⟨?_, by simp [hf.map_zero, hg.map_zero],
    fun a b c habc ↦ hg.triangle _ _ _ (hf.triangle a b c habc)⟩
  rintro ⟨y, hy⟩
  have hex : ∃ x : ℝ≥0, f x ≠ 0 := by
    by_contra! h
    exact hf.nonconst ⟨0, funext h⟩
  obtain ⟨x, hx⟩ := hex
  have h0 : g (f 0) = y := congrFun hy 0
  have hx' : g (f x) = y := congrFun hy x
  rw [hf.map_zero, hg.map_zero] at h0
  rw [← h0, hg.eq_zero_iff] at hx'
  exact hx hx'

/-- Characterization of metric convexity for monotone functions vanishing at `0`: non-constancy
and subadditivity on strictly positive inputs. -/
theorem isMetricallyConvex_iff_add_le_of_monotone {f : ℝ≥0 → ℝ≥0} (hmono : Monotone f)
    (h0 : f 0 = 0) :
    IsMetricallyConvex f ↔
      (¬ ∃ c : ℝ≥0, f = Function.const ℝ≥0 c) ∧
        ∀ b c : ℝ≥0, 0 < b → 0 < c → f (b + c) ≤ f b + f c := by
  refine ⟨fun hf ↦ ⟨hf.nonconst, fun b c _ _ ↦ hf.triangle (b + c) b c le_rfl⟩,
    fun ⟨hnc, hadd⟩ ↦ ⟨hnc, h0, fun a b c habc ↦ ?_⟩⟩
  rcases eq_or_ne a 0 with rfl | _
  · simp [h0]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_add] at habc
    simpa [h0] using hmono habc
  rcases eq_or_ne c 0 with rfl | hc
  · rw [add_zero] at habc
    simpa [h0] using hmono habc
  exact (hmono habc).trans (hadd b c (pos_iff_ne_zero.mpr hb) (pos_iff_ne_zero.mpr hc))

/-- Type copy of `X` equipped with the metric `fun x y ↦ f (nndist x y)` induced by a metrically
convex function `f : ℝ≥0 → ℝ≥0`. -/
@[ext]
structure MetricallyConvexSpace (f : ℝ≥0 → ℝ≥0) (X : Type*) where
  /-- Underlying point in `X`. -/
  val : X

/-- Canonical bijection between `X` and `Metric.MetricallyConvexSpace f X`. -/
def toMetricallyConvexSpace (f : ℝ≥0 → ℝ≥0) (X : Type*) :
    X ≃ MetricallyConvexSpace f X where
  toFun := MetricallyConvexSpace.mk
  invFun := MetricallyConvexSpace.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equational unfolding of `Metric.toMetricallyConvexSpace`. -/
theorem toMetricallyConvexSpace_def (f : ℝ≥0 → ℝ≥0) (X : Type*) (x : X) :
    toMetricallyConvexSpace f X x = ⟨x⟩ := rfl

@[simp, grind =]
theorem toMetricallyConvexSpace_val (f : ℝ≥0 → ℝ≥0) (X : Type*) (x : X) :
    (toMetricallyConvexSpace f X x).val = x := rfl

@[simp, grind =]
theorem toMetricallyConvexSpace_symm_apply (f : ℝ≥0 → ℝ≥0) (X : Type*)
    (x : MetricallyConvexSpace f X) :
    (toMetricallyConvexSpace f X).symm x = x.val := rfl

instance instNonemptyMetricallyConvexSpace (f : ℝ≥0 → ℝ≥0) (X : Type*) [Nonempty X] :
    Nonempty (MetricallyConvexSpace f X) :=
  Nonempty.map (toMetricallyConvexSpace f X) inferInstance

instance instNontrivialMetricallyConvexSpace (f : ℝ≥0 → ℝ≥0) (X : Type*) [Nontrivial X] :
    Nontrivial (MetricallyConvexSpace f X) :=
  (toMetricallyConvexSpace f X).injective.nontrivial

/-- Metric space structure on `Metric.MetricallyConvexSpace f X` when `X` is a metric space and
`f` is metrically convex. -/
@[instance_reducible]
noncomputable instance instMetricSpaceMetricallyConvexSpace {f : ℝ≥0 → ℝ≥0}
    [hf : IsMetricallyConvex f] (X : Type*) [MetricSpace X] :
    MetricSpace (MetricallyConvexSpace f X) where
  dist x y := (f (nnDist x.val y.val) : ℝ)
  dist_self x := by simp [hf.map_zero]
  dist_comm x y := by simp [nnDist_comm]
  dist_triangle x y z := by
    exact_mod_cast hf.triangle (nnDist x.val z.val) (nnDist x.val y.val) (nnDist y.val z.val)
      (nnDist_triangle x.val y.val z.val)
  eq_of_dist_eq_zero {x y} h := by
    have hnn : f (nnDist x.val y.val) = 0 := NNReal.coe_eq_zero.mp h
    exact MetricallyConvexSpace.ext (nnDist_eq_zero.mp (hf.eq_zero_iff.mp hnn))

/-- Distance in `Metric.MetricallyConvexSpace f X` in terms of `nndist` in `X`. -/
@[simp, grind =]
theorem dist_metricallyConvexSpace {f : ℝ≥0 → ℝ≥0} [IsMetricallyConvex f]
    {X : Type*} [MetricSpace X] (x y : MetricallyConvexSpace f X) :
    dist x y = (f (nnDist x.val y.val) : ℝ) := rfl

/-- Extended distance in `Metric.MetricallyConvexSpace f X` in terms of `nndist` in `X`. -/
@[simp, grind =]
theorem edist_metricallyConvexSpace {f : ℝ≥0 → ℝ≥0} [IsMetricallyConvex f]
    {X : Type*} [MetricSpace X] (x y : MetricallyConvexSpace f X) :
    edist x y = (f (nnDist x.val y.val) : ℝ≥0∞) := by
  rw [edist_dist, dist_metricallyConvexSpace, ENNReal.ofReal_coe_nnreal]

/-- Active nonnegative distance range $A(X) \subseteq \mathbb{R}_{\ge 0}$ consisting of all
$r \ge \mathrm{s}(X)$ bounded above by $\mathrm{ediam}(X)$ when $\mathrm{ediam}(X) < \infty$. -/
def metricDistRange (X : Type*) [PseudoMetricSpace X] : Set ℝ≥0 :=
  {r : ℝ≥0 | sepRadius X ≤ (r : ℝ≥0∞) ∧
    (ediam (Set.univ : Set X) < ⊤ → (r : ℝ≥0∞) ≤ ediam (Set.univ : Set X))}

/-- Membership characterization for `Metric.metricDistRange`. -/
@[simp, grind =]
theorem mem_metricDistRange_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ≥0} :
    r ∈ metricDistRange X ↔
      sepRadius X ≤ (r : ℝ≥0∞) ∧
        (ediam (Set.univ : Set X) < ⊤ → (r : ℝ≥0∞) ≤ ediam (Set.univ : Set X)) :=
  Iff.rfl

/-- For distinct points `x ≠ y` in a pseudometric space `X`, `nndist x y` lies in
`Metric.metricDistRange X`. -/
theorem nndist_mem_metricDistRange {X : Type*} [PseudoMetricSpace X] {x y : X} (h : x ≠ y) :
    nnDist x y ∈ metricDistRange X := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [← eDist_nnDist]
    exact sepRadius_le_edist h
  · rw [← eDist_nnDist]
    exact edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)

/-- Quantitative Gromov–Hausdorff bound between `X` and `Metric.MetricallyConvexSpace f X`:
$2\,\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, f(X)) \le
\sup_{r \in A(X)} \mathrm{edist}(r, f(r))$. -/
theorem correspondenceEGHDist_metricallyConvexSpace_le (f : ℝ≥0 → ℝ≥0) [IsMetricallyConvex f]
    (X : Type*) [MetricSpace X] :
    2 * correspondenceEGHDist X (MetricallyConvexSpace f X) ≤
      ⨆ r ∈ metricDistRange X, edist (r : ℝ) (f r : ℝ) := by
  let R : Set (X × MetricallyConvexSpace f X) :=
    {p | p.2 = toMetricallyConvexSpace f X p.1}
  have hR : IsCorrespondence R :=
    ⟨fun x ↦ ⟨toMetricallyConvexSpace f X x, rfl⟩, fun y ↦ ⟨y.val, rfl⟩⟩
  have hed : edistortion R ≤ ⨆ r ∈ metricDistRange X, edist (r : ℝ) (f r : ℝ) := by
    rw [edistortion_le_iff]
    rintro ⟨x, x'⟩ (hx : x' = toMetricallyConvexSpace f X x)
      ⟨y, y'⟩ (hy : y' = toMetricallyConvexSpace f X y)
    subst hx hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · have hr : nnDist x y ∈ metricDistRange X := nndist_mem_metricDistRange hxy
      change edist (dist x y)
        (dist (toMetricallyConvexSpace f X x) (toMetricallyConvexSpace f X y)) ≤ _
      rw [dist_metricallyConvexSpace, toMetricallyConvexSpace_val, toMetricallyConvexSpace_val,
        ← coe_nnDist]
      exact le_iSup₂ (f := fun (r : ℝ≥0) (_ : r ∈ metricDistRange X) ↦ edist (r : ℝ) (f r : ℝ))
        (nnDist x y) hr
  calc
    2 * correspondenceEGHDist X (MetricallyConvexSpace f X)
      = 2 * ((⨅ (S : Set (X × MetricallyConvexSpace f X)) (_ : IsCorrespondence S),
          edistortion S) / 2) := by rw [correspondenceEGHDist_def]
    _ = ⨅ (S : Set (X × MetricallyConvexSpace f X)) (_ : IsCorrespondence S),
          edistortion S :=
        ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
    _ ≤ edistortion R := iInf₂_le R hR
    _ ≤ ⨆ r ∈ metricDistRange X, edist (r : ℝ) (f r : ℝ) := hed

end MetricallyConvex

section ShiftAndLadder

/-- Additive shift function on `ℝ≥0` mapping `0` to `0` and positive `r` to `r + c`. -/
noncomputable def shiftFun (c r : ℝ≥0) : ℝ≥0 :=
  if r = 0 then 0 else r + c

/-- Equational unfolding of `Metric.shiftFun`. -/
theorem shiftFun_def (c r : ℝ≥0) : shiftFun c r = if r = 0 then 0 else r + c := rfl

@[simp, grind =]
theorem shiftFun_zero (c : ℝ≥0) : shiftFun c 0 = 0 := by
  simp [shiftFun_def]

@[simp]
theorem shiftFun_of_ne_zero {c r : ℝ≥0} (hr : r ≠ 0) : shiftFun c r = r + c := by
  simp [shiftFun_def, hr]

/-- For `0 < c`, `Metric.shiftFun c` is metrically convex. -/
theorem isMetricallyConvex_shiftFun {c : ℝ≥0} (hc : 0 < c) : IsMetricallyConvex (shiftFun c) := by
  refine ⟨?_, shiftFun_zero c, fun a b d habd ↦ ?_⟩
  · rintro ⟨y, hy⟩
    have h0 : shiftFun c 0 = y := congrFun hy 0
    have h1 : shiftFun c 1 = y := congrFun hy 1
    rw [shiftFun_zero] at h0
    rw [shiftFun_of_ne_zero one_ne_zero, ← h0] at h1
    exact hc.ne' (add_eq_zero.mp h1).2
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [shiftFun_of_ne_zero ha]
      rcases eq_or_ne b 0 with rfl | hb
      · rw [zero_add] at habd
        have hd : d ≠ 0 := fun h ↦ ha (le_antisymm (h ▸ habd) bot_le)
        rw [shiftFun_zero, zero_add, shiftFun_of_ne_zero hd]
        gcongr
      · rcases eq_or_ne d 0 with rfl | hd
        · rw [add_zero] at habd
          rw [shiftFun_of_ne_zero hb, shiftFun_zero, add_zero]
          gcongr
        · rw [shiftFun_of_ne_zero hb, shiftFun_of_ne_zero hd]
          calc
            a + c ≤ (b + d) + c := by gcongr
            _ ≤ (b + c) + (d + c) := by
              rw [add_assoc b c (d + c), add_left_comm b c (d + c), ← add_assoc b d c]
              exact le_add_self

/-- Typeclass instance registering metric convexity of `Metric.shiftFun c` for nonzero `c`. -/
instance instIsMetricallyConvexShiftFun (c : ℝ≥0) [NeZero c] :
    IsMetricallyConvex (shiftFun c) :=
  isMetricallyConvex_shiftFun (NeZero.pos c)

/-- Additive distance-shifted metric space $X + c$ for $c > 0$. -/
abbrev MetricShift (c : ℝ≥0) (X : Type*) : Type _ :=
  MetricallyConvexSpace (shiftFun c) X

/-- Real distance between distinct points in `Metric.MetricShift c X` shifts by `c`. -/
theorem dist_metricShift_of_ne (c : ℝ≥0) [NeZero c] {X : Type*} [MetricSpace X]
    {x y : MetricShift c X} (h : x ≠ y) :
    dist x y = dist x.val y.val + (c : ℝ) := by
  have hne : nnDist x.val y.val ≠ 0 :=
    fun h0 ↦ h (MetricallyConvexSpace.ext (nnDist_eq_zero.mp h0))
  rw [dist_metricallyConvexSpace, shiftFun_of_ne_zero hne, NNReal.coe_add, coe_nnDist]

/-- Extended distance between distinct points in `Metric.MetricShift c X` shifts by `c`. -/
theorem edist_metricShift_of_ne (c : ℝ≥0) [NeZero c] {X : Type*} [MetricSpace X]
    {x y : MetricShift c X} (h : x ≠ y) :
    edist x y = edist x.val y.val + (c : ℝ≥0∞) := by
  have hne : nnDist x.val y.val ≠ 0 :=
    fun h0 ↦ h (MetricallyConvexSpace.ext (nnDist_eq_zero.mp h0))
  rw [edist_metricallyConvexSpace, shiftFun_of_ne_zero hne, ENNReal.coe_add, eDist_nnDist]

/-- Separation radius of `Metric.MetricShift c X` equals `sepRadius X + c`. -/
@[simp]
theorem sepRadius_metricShift (c : ℝ≥0) [NeZero c] (X : Type*) [MetricSpace X] :
    sepRadius (MetricShift c X) = sepRadius X + (c : ℝ≥0∞) := by
  simp only [sepRadius_def]
  have hrw : ∀ x y : MetricShift c X,
      (⨅ (_ : x ≠ y), edist x y) = (⨅ (_ : x.val ≠ y.val), edist x.val y.val + (c : ℝ≥0∞)) := by
    intro x y
    by_cases h : x = y
    · simp [h]
    · have hv : x.val ≠ y.val := fun hv ↦ h (MetricallyConvexSpace.ext hv)
      simp [h, hv, edist_metricShift_of_ne c h]
  simp_rw [hrw, ← ENNReal.iInf_add]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun h ↦ ?_
    exact iInf₂_le_of_le (⟨x⟩ : MetricShift c X) ⟨y⟩ (iInf_le _ h)
  · refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun h ↦ ?_
    exact iInf₂_le_of_le x.val y.val (iInf_le _ h)

/-- Triangle defect of `Metric.MetricShift c X` equals `triangleDefect X + c`. -/
@[simp]
theorem triangleDefect_metricShift (c : ℝ≥0) [NeZero c] (X : Type*) [MetricSpace X] :
    triangleDefect (MetricShift c X) = triangleDefect X + (c : ℝ≥0∞) := by
  simp only [triangleDefect_def]
  have hrw : ∀ x y z : MetricShift c X,
      (⨅ (_ : x ≠ y) (_ : y ≠ z) (_ : x ≠ z), edist x y + edist y z - edist x z) =
      (⨅ (_ : x.val ≠ y.val) (_ : y.val ≠ z.val) (_ : x.val ≠ z.val),
        (edist x.val y.val + edist y.val z.val - edist x.val z.val) + (c : ℝ≥0∞)) := by
    intro x y z
    by_cases hxy : x = y
    · simp [hxy]
    · by_cases hyz : y = z
      · simp [hyz]
      · by_cases hxz : x = z
        · simp [hxz]
        · have hxy' : x.val ≠ y.val := fun h ↦ hxy (MetricallyConvexSpace.ext h)
          have hyz' : y.val ≠ z.val := fun h ↦ hyz (MetricallyConvexSpace.ext h)
          have hxz' : x.val ≠ z.val := fun h ↦ hxz (MetricallyConvexSpace.ext h)
          simp only [iInf_pos hxy, iInf_pos hyz, iInf_pos hxz,
            iInf_pos hxy', iInf_pos hyz', iInf_pos hxz']
          rw [edist_metricShift_of_ne c hxy, edist_metricShift_of_ne c hyz,
            edist_metricShift_of_ne c hxz]
          have htri : dist x.val z.val ≤ dist x.val y.val + dist y.val z.val :=
            dist_triangle x.val y.val z.val
          have hc0 : (0 : ℝ) ≤ (c : ℝ) := c.coe_nonneg
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal]
          rw [← ENNReal.ofReal_add dist_nonneg hc0, ← ENNReal.ofReal_add dist_nonneg hc0,
            ← ENNReal.ofReal_add dist_nonneg hc0,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_sub _ (by positivity)]
          rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, ← ENNReal.ofReal_sub _ dist_nonneg,
            ← ENNReal.ofReal_add (sub_nonneg.mpr htri) hc0]
          congr 1
          ring
  simp_rw [hrw, ← ENNReal.iInf_add]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun z ↦
      le_iInf fun hxy ↦ le_iInf fun hyz ↦ le_iInf fun hxz ↦ ?_
    exact iInf₂_le_of_le (⟨x⟩ : MetricShift c X) ⟨y⟩
      (iInf_le_of_le ⟨z⟩ (iInf_le_of_le hxy (iInf_le_of_le hyz (iInf_le _ hxz))))
  · refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun z ↦
      le_iInf fun hxy ↦ le_iInf fun hyz ↦ le_iInf fun hxz ↦ ?_
    exact iInf₂_le_of_le x.val y.val
      (iInf_le_of_le z.val (iInf_le_of_le hxy (iInf_le_of_le hyz (iInf_le _ hxz))))

private lemma mapEDistortion_metricShift (c : ℝ≥0) [NeZero c] {X : Type*} [MetricSpace X]
    (f : Equiv.Perm X) :
    let e := toMetricallyConvexSpace (shiftFun c) X
    mapEDistortion ((e.symm.trans f).trans e) = mapEDistortion f := by
  let e := toMetricallyConvexSpace (shiftFun c) X
  let g : Equiv.Perm (MetricShift c X) := (e.symm.trans f).trans e
  have hterm : ∀ x y : MetricShift c X,
      edist (dist x y) (dist (g x) (g y)) =
        edist (dist x.val y.val) (dist (f x.val) (f y.val)) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hgxy : g x ≠ g y := g.injective.ne hxy
      rw [dist_metricShift_of_ne c hxy, dist_metricShift_of_ne c hgxy]
      change edist (dist x.val y.val + (c : ℝ)) (dist (f x.val) (f y.val) + (c : ℝ)) = _
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
  refine le_antisymm ?_ ?_ <;> rw [mapEDistortion_le_iff] <;> intro x y
  · rw [hterm x y]
    exact edist_dist_le_mapEDistortion f x.val y.val
  · have h := edist_dist_le_mapEDistortion g (e x) (e y)
    rwa [hterm (e x) (e y), toMetricallyConvexSpace_val, toMetricallyConvexSpace_val] at h

/-- Automorphism distortion of `Metric.MetricShift c X` equals `autDistortion X`. -/
@[simp]
theorem autDistortion_metricShift (c : ℝ≥0) [NeZero c] (X : Type*) [MetricSpace X] :
    autDistortion (MetricShift c X) = autDistortion X := by
  let e := toMetricallyConvexSpace (shiftFun c) X
  refine le_antisymm ?_ ?_ <;> rw [le_autDistortion_iff]
  · intro f hf
    let g : Equiv.Perm (MetricShift c X) := (e.symm.trans f).trans e
    have hg : g ≠ 1 := by
      intro h
      apply hf
      ext x
      have hx := Equiv.Perm.congr_fun h (e x)
      simp only [g, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply] at hx
      exact e.injective hx
    rw [← mapEDistortion_metricShift c f]
    exact autDistortion_le_mapEDistortion hg
  · intro g hg
    let f : Equiv.Perm X := (e.trans g).trans e.symm
    have hf : f ≠ 1 := by
      intro h
      apply hg
      ext x
      have hx := Equiv.Perm.congr_fun h (e.symm x)
      simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.Perm.one_apply] at hx
      exact hx
    have hconj : (e.symm.trans f).trans e = g := by
      ext x
      simp [f]
    rw [← hconj, mapEDistortion_metricShift c f]
    exact autDistortion_le_mapEDistortion hf

/-- Correspondence Gromov–Hausdorff distance between `X` and `Metric.MetricShift c X` satisfies
$2\,\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, X + c) \le c$. -/
theorem correspondenceEGHDist_metricShift_le (c : ℝ≥0) [NeZero c] (X : Type*) [MetricSpace X] :
    2 * correspondenceEGHDist X (MetricShift c X) ≤ c := by
  refine (correspondenceEGHDist_metricallyConvexSpace_le (shiftFun c) X).trans
    (iSup₂_le fun r _ ↦ ?_)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [shiftFun_of_ne_zero hr0, NNReal.coe_add, edist_dist, Real.dist_eq, sub_add_cancel_left,
      abs_neg, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Discrete $\varepsilon$-ladder function $l_\varepsilon(r) = \lceil r / \varepsilon \rceil
\varepsilon$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def ladder (ε r : ℝ≥0) : ℝ≥0 :=
  (Nat.ceil ((r : ℝ) / (ε : ℝ)) : ℝ≥0) * ε

/-- Equational unfolding of `Metric.ladder`. -/
theorem ladder_def (ε r : ℝ≥0) :
    ladder ε r = (Nat.ceil ((r : ℝ) / (ε : ℝ)) : ℝ≥0) * ε := rfl

@[simp, grind =]
theorem ladder_zero (ε : ℝ≥0) : ladder ε 0 = 0 := by
  simp [ladder_def]

/-- For `0 < ε`, `Metric.ladder ε` is metrically convex. -/
theorem isMetricallyConvex_ladder {ε : ℝ≥0} (hε : 0 < ε) : IsMetricallyConvex (ladder ε) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  refine ⟨?_, ladder_zero ε, fun a b c habc ↦ ?_⟩
  · rintro ⟨y, hy⟩
    have h0 : ladder ε 0 = y := congrFun hy 0
    have h1 : ladder ε ε = y := congrFun hy ε
    rw [ladder_zero] at h0
    have hce : Nat.ceil ((ε : ℝ) / (ε : ℝ)) = 1 := by
      rw [div_self hεR.ne', Nat.ceil_one]
    rw [ladder_def, hce, Nat.cast_one, one_mul, ← h0] at h1
    exact hε.ne' h1
  · have hdiv : (a : ℝ) / (ε : ℝ) ≤ (b : ℝ) / (ε : ℝ) + (c : ℝ) / (ε : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr habc) hεR.le
    have hceil : Nat.ceil ((a : ℝ) / (ε : ℝ)) ≤
        Nat.ceil ((b : ℝ) / (ε : ℝ)) + Nat.ceil ((c : ℝ) / (ε : ℝ)) :=
      (Nat.ceil_mono hdiv).trans (Nat.ceil_add_le _ _)
    rw [ladder_def, ladder_def, ladder_def, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) hε.le

/-- Typeclass instance registering metric convexity of `Metric.ladder ε` for nonzero `ε`. -/
instance instIsMetricallyConvexLadder (ε : ℝ≥0) [NeZero ε] :
    IsMetricallyConvex (ladder ε) :=
  isMetricallyConvex_ladder (NeZero.pos ε)

/-- Pointwise approximation bound for the $\varepsilon$-ladder:
$\mathrm{edist}(r, l_\varepsilon(r)) \le \varepsilon$ for all $r \in \mathbb{R}_{\ge 0}$. -/
theorem edist_ladder_le {ε : ℝ≥0} (hε : 0 < ε) (r : ℝ≥0) :
    edist (r : ℝ) (ladder ε r : ℝ) ≤ ε := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / (ε : ℝ) := div_nonneg r.coe_nonneg hεR.le
  have hle : (r : ℝ) ≤ (ladder ε r : ℝ) := by
    rw [ladder_def, NNReal.coe_mul, NNReal.coe_natCast, ← div_le_iff₀ hεR]
    exact Nat.le_ceil _
  have hlt : (ladder ε r : ℝ) < (r : ℝ) + (ε : ℝ) := by
    rw [ladder_def, NNReal.coe_mul, NNReal.coe_natCast, ← lt_div_iff₀ hεR, add_div,
      div_self hεR.ne']
    exact Nat.ceil_lt_add_one hr0
  rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_coe_nnreal

/-- Quantitative Gromov–Hausdorff bound for the $\varepsilon$-ladder transform:
$2\,\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, l_\varepsilon(X)) \le \varepsilon$. -/
theorem correspondenceEGHDist_metricallyConvexSpace_ladder_le (ε : ℝ≥0) [NeZero ε]
    (X : Type*) [MetricSpace X] :
    2 * correspondenceEGHDist X (MetricallyConvexSpace (ladder ε) X) ≤ ε :=
  (correspondenceEGHDist_metricallyConvexSpace_le (ladder ε) X).trans
    (iSup₂_le fun r _ ↦ edist_ladder_le (NeZero.pos ε) r)

end ShiftAndLadder

end Metric
