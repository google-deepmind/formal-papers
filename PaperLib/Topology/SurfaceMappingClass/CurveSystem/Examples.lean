module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import TauCeti.Topology.Circle.MatrixAction

import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Curve-System and Pants-Graph Base Cases and Sharpness Counterexamples

Base cases and sharpness counterexamples (under standard Lean axioms) for essential simple closed
curves, geometric
intersection numbers, the Farey graph, and the Hatcher--Thurston pants graph:
- Genus $g = 0$ ($S^2$): emptiness of `EssentialCurveClass S²`, uniqueness of the empty pants
  decomposition, and connectivity of `pantsGraph S²`.
- Genus $g = 1$ ($T^2$ and Farey graph): geometric intersection numbers of the meridian and
  longitude on `Circle × Circle`, Euclidean-descent connectivity of `fareyGraph`, and primitive
  linear torus curves `torusLinearCurve` / `torusLinearCurveClass`.
- Sharpness counterexamples: necessity of $S$-moves for pants-graph connectivity
  (`pantsAMoveGraph`) and failure of finite pants decompositions on the non-compact disjoint union
  `Σ _: ℕ, Circle × Circle`.

## Main declarations

- `TopologicalSpace.isEmpty_essentialCurveClass_of_simplyConnectedSpace`,
  `TopologicalSpace.isEmpty_essentialCurveClass_sphere_two`,
  `TopologicalSpace.instUniquePantsDecompositionSphereTwo`,
  `TopologicalSpace.unique_pantsDecomposition_sphere_two`,
  `TopologicalSpace.connected_pantsGraph_sphere_two`
- `TopologicalSpace.torusMeridianClass`, `TopologicalSpace.torusLongitudeClass`,
  `TopologicalSpace.geomIntersectionNum_torusMeridian_torusLongitude`,
  `TopologicalSpace.geomIntersectionNum_torusMeridian_self`, `TopologicalSpace.PrimitiveSlope`,
  `TopologicalSpace.fareyGraph`, `TopologicalSpace.connected_fareyGraph`,
  `TopologicalSpace.torusLinearCurve`,
  `TopologicalSpace.isEssentialSimpleClosedCurve_torusLinearCurve`,
  `TopologicalSpace.torusLinearCurveClass`, `TopologicalSpace.torusLinearCurveClass_eq_congr`,
  `TopologicalSpace.geomIntersectionNum_torusLinearCurveClass_eq_one`
- `TopologicalSpace.not_isPantsAMove_left_of_exists_geomIntersectionNum_one`,
  `TopologicalSpace.not_connected_pantsAMoveGraph_of_singleton_and_dual`,
  `TopologicalSpace.isEmpty_pantsDecomposition_sigma_torus`,
  `TopologicalSpace.not_connected_pantsGraph_sigma_torus`

## Source correspondence

:
-
  `isEmpty_essentialCurveClass_sphere_two`, `unique_pantsDecomposition_sphere_two`,
  `connected_pantsGraph_sphere_two`, `geomIntersectionNum_torusMeridian_torusLongitude`,
  `geomIntersectionNum_torusMeridian_self`, `PrimitiveSlope`, `fareyGraph`,
  `connected_fareyGraph`, `torusLinearCurveClass`,
  `geomIntersectionNum_torusLinearCurveClass_eq_one`,
  `not_isPantsAMove_left_of_exists_geomIntersectionNum_one`,
  `not_connected_pantsAMoveGraph_of_singleton_and_dual`,
  `isEmpty_pantsDecomposition_sigma_torus`, `not_connected_pantsGraph_sigma_torus`.
-/

@[expose] public section

open Set Topology
open scoped unitInterval

namespace TopologicalSpace

section BaseCasesAndSharpness

/-! ### 1. Genus $g = 0$: The Two-Sphere $S^2$ -/

/-- A simply connected space has no essential simple closed curve classes. -/
theorem isEmpty_essentialCurveClass_of_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] : IsEmpty (EssentialCurveClass X) :=
  ⟨fun α ↦ by
    obtain ⟨C, hC, _⟩ := EssentialCurveClass.mk_surjective α
    exact not_isEssentialSimpleClosedCurve_of_simplyConnectedSpace C hC⟩

/-- The unit two-sphere $S^2 \subset \mathbb{R}^3$ has no essential simple closed curve classes. -/
theorem isEmpty_essentialCurveClass_sphere_two :
    IsEmpty (EssentialCurveClass (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  exact isEmpty_essentialCurveClass_of_simplyConnectedSpace

/-- Canonical `Unique` instance on `PantsDecomposition S²`: the empty curve system is unique. -/
instance instUniquePantsDecompositionSphereTwo :
    Unique (PantsDecomposition (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) where
  default :=
    ⟨∅, isPantsDecomposition_iff.mpr ⟨isDisjointCurveSystem_empty, fun Q _ _ ↦ by
      have := isEmpty_essentialCurveClass_sphere_two; exact Finset.eq_empty_of_isEmpty Q⟩⟩
  uniq P := Subtype.ext <| by
    have := isEmpty_essentialCurveClass_sphere_two; exact Finset.eq_empty_of_isEmpty P.val

/-- Base case $g = 0$: `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` admits a unique pants
decomposition, namely the empty curve system. -/
theorem unique_pantsDecomposition_sphere_two :
    ∃ P : PantsDecomposition (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      P.val = ∅ ∧ ∀ Q, Q = P :=
  ⟨default, rfl, fun Q ↦ Unique.eq_default Q⟩

/-- Base case $g = 0$: the Hatcher--Thurston pants graph of $S^2$ is connected. -/
theorem connected_pantsGraph_sphere_two :
    (pantsGraph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).Connected :=
  ⟨fun P Q ↦ by rw [Subsingleton.elim P Q]⟩

/-! ### 2. Genus $g = 1$: The Two-Torus $T^2$ and the Farey Graph -/

/-- Ambient-isotopy class of the meridian circle $S^1 \times \{1\}$ on `Circle × Circle`. -/
noncomputable def torusMeridianClass : EssentialCurveClass (Circle × Circle) :=
  EssentialCurveClass.mk torusMeridianCurve isEssentialSimpleClosedCurve_torusMeridianCurve

/-- Definitional unfolding of `torusMeridianClass`. -/
theorem torusMeridianClass_def :
    torusMeridianClass =
      EssentialCurveClass.mk torusMeridianCurve isEssentialSimpleClosedCurve_torusMeridianCurve :=
  rfl

/-- Ambient-isotopy class of the longitude circle $\{1\} \times S^1$ on `Circle × Circle`. -/
noncomputable def torusLongitudeClass : EssentialCurveClass (Circle × Circle) :=
  EssentialCurveClass.mk torusLongitudeCurve isEssentialSimpleClosedCurve_torusLongitudeCurve

/-- Definitional unfolding of `torusLongitudeClass`. -/
theorem torusLongitudeClass_def :
    torusLongitudeClass =
      EssentialCurveClass.mk torusLongitudeCurve isEssentialSimpleClosedCurve_torusLongitudeCurve :=
  rfl

/-- The meridian and longitude on `Circle × Circle` have geometric intersection number `1`. -/
theorem geomIntersectionNum_torusMeridian_torusLongitude :
    geomIntersectionNum torusMeridianClass torusLongitudeClass = 1 := by
  refine le_antisymm ?_ ?_
  · have hinter : torusMeridianCurve ∩ torusLongitudeCurve =
        {((1 : Circle), (1 : Circle))} := by ext ⟨a, b⟩; simp [and_comm]
    calc geomIntersectionNum torusMeridianClass torusLongitudeClass
        ≤ (torusMeridianCurve ∩ torusLongitudeCurve).encard := geomIntersectionNum_le_encard rfl rfl
      _ = 1 := by rw [hinter, Set.encard_singleton]
  · refine le_iInf fun C₁ ↦ le_iInf fun ⟨h₁, hα⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨h₂, hβ⟩ ↦ ?_
    refine Set.one_le_encard_iff_nonempty.mpr ?_; by_contra hne
    have hdisj : Disjoint C₁ C₂ :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    rw [torusMeridianClass, EssentialCurveClass.mk_eq_mk_iff] at hα
    rw [torusLongitudeClass, EssentialCurveClass.mk_eq_mk_iff] at hβ
    obtain ⟨Φ₁, hΦ₁⟩ := hα.symm; obtain ⟨Φ₂, hΦ₂⟩ := hβ.symm
    let Ψ : TauCeti.AmbientIsotopy (Circle × Circle) := Φ₂.trans Φ₁.symm
    have hmiss : ∀ b : Circle, (Ψ.finalHomeomorph (1, b)).2 ≠ 1 := by
      intro b hb
      have h1 : Φ₁.finalHomeomorph (Ψ.finalHomeomorph (1, b)) ∈ C₁ := by
        rw [← hΦ₁]; exact ⟨Ψ.finalHomeomorph (1, b), mem_torusMeridianCurve_iff.mpr hb, rfl⟩
      have h2 : Φ₁.finalHomeomorph (Ψ.finalHomeomorph (1, b)) ∈ C₂ := by
        rw [← hΦ₂]
        exact ⟨(1, b), by simp, by
          simp [Ψ, TauCeti.AmbientIsotopy.finalHomeomorph_trans,
            TauCeti.AmbientIsotopy.finalHomeomorph_symm]⟩
      exact Set.disjoint_left.mp hdisj h1 h2
    let γ₁ : Path (Ψ.finalHomeomorph (1, 1)).2 (Ψ.finalHomeomorph (1, 1)).2 :=
      ⟨⟨fun t ↦ (Ψ.finalHomeomorph (1, Circle.expLoop t)).2, by fun_prop⟩, by simp, by simp⟩
    let F : C(I × I, Circle) :=
      ⟨fun p ↦ (Ψ.toContinuousMap (p.1, (1, Circle.expLoop p.2))).2, by fun_prop⟩
    have hdeg : Circle.degree Circle.expLoop = Circle.degree γ₁ := by
      refine Circle.degree_eq_of_homotopy _ _ F (fun t ↦ ?_) (fun t ↦ by simp [F, γ₁]) (fun s ↦ ?_)
      · change (Ψ.toContinuousMap (0, (1, Circle.expLoop t))).2 = Circle.expLoop t
        rw [Ψ.map_zero_left]
      · change (Ψ.toContinuousMap (s, (1, Circle.expLoop 0))).2 =
          (Ψ.toContinuousMap (s, (1, Circle.expLoop 1))).2
        simp only [Circle.expLoop_apply, Set.Icc.coe_zero, mul_zero, Circle.exp_zero,
          Set.Icc.coe_one, mul_one, Circle.exp_two_pi]
    rw [Circle.degree_expLoop,
      Circle.degree_eq_zero_of_forall_ne γ₁ (fun t ↦ hmiss (Circle.expLoop t))] at hdeg
    exact one_ne_zero hdeg

/-- The meridian on `Circle × Circle` has geometric self-intersection number `0`. -/
theorem geomIntersectionNum_torusMeridian_self :
    geomIntersectionNum torusMeridianClass torusMeridianClass = 0 := by
  let e : (I × (Circle × Circle)) ≃ₜ (I × (Circle × Circle)) :=
    ⟨⟨fun p ↦ (p.1, (p.2.1, Circle.exp (Real.pi * p.1) * p.2.2)),
      fun p ↦ (p.1, (p.2.1, (Circle.exp (Real.pi * p.1))⁻¹ * p.2.2)),
      fun ⟨_, _, _⟩ ↦ by simp, fun ⟨_, _, _⟩ ↦ by simp⟩, by fun_prop, by fun_prop⟩
  let Φ : TauCeti.AmbientIsotopy (Circle × Circle) :=
    ⟨⟨fun p ↦ (p.2.1, Circle.exp (Real.pi * p.1) * p.2.2), by fun_prop⟩,
      e.isHomeomorph, fun ⟨_, _⟩ ↦ by simp⟩
  rw [geomIntersectionNum_eq_zero_iff]
  refine ⟨torusMeridianCurve, isEssentialSimpleClosedCurve_torusMeridianCurve,
    Φ.finalHomeomorph '' torusMeridianCurve,
    isEssentialSimpleClosedCurve_torusMeridianCurve.image Φ.finalHomeomorph, rfl,
    EssentialCurveClass.mk_eq_mk_iff.mpr (IsAmbientlyIsotopicSet.symm ⟨Φ, rfl⟩), ?_⟩
  rw [Set.disjoint_left]; rintro ⟨a, b⟩ h1 ⟨⟨a', b'⟩, hb', heq⟩
  rw [mem_torusMeridianCurve_iff] at h1 hb'; dsimp only at h1 hb'
  have h3 : Circle.exp Real.pi * b' = b := by
    simpa [Φ, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply] using congrArg Prod.snd heq
  rw [hb', mul_one, h1] at h3; exact Circle.exp_pi_ne_one h3

/-- Primitive integer slope pairs `(p, q) ∈ ℤ × ℤ` with `gcd(p, q) = 1`. -/
abbrev PrimitiveSlope : Type := {v : ℤ × ℤ // Int.gcd v.1 v.2 = 1}

/-- The *Farey graph* on `PrimitiveSlope`: two primitive slopes `(p, q)` and `(r, s)` are adjacent
if and only if `|p * s - q * r| = 1`. -/
def fareyGraph : SimpleGraph PrimitiveSlope where
  Adj u w := |u.val.1 * w.val.2 - u.val.2 * w.val.1| = 1
  symm := ⟨fun u w h ↦ by
    rw [show w.val.1 * u.val.2 - w.val.2 * u.val.1 =
        -(u.val.1 * w.val.2 - u.val.2 * w.val.1) by ring, abs_neg]
    exact h⟩
  loopless := ⟨fun u h ↦ by
    rw [show u.val.1 * u.val.2 - u.val.2 * u.val.1 = 0 by ring, abs_zero] at h; exact zero_ne_one h⟩

/-- Adjacency characterization for `fareyGraph`. -/
@[simp, grind =] theorem fareyGraph_adj {u w : PrimitiveSlope} :
    fareyGraph.Adj u w ↔ |u.val.1 * w.val.2 - u.val.2 * w.val.1| = 1 := Iff.rfl

private lemma exists_smaller_farey_neighbor {p q : ℤ} (hgcd : Int.gcd p q = 1)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ w : PrimitiveSlope,
      fareyGraph.Adj ⟨(p, q), hgcd⟩ w ∧ w.val.1.natAbs + w.val.2.natAbs < p.natAbs + q.natAbs := by
  let r₀ : ℤ := -Int.gcdB p q; let s₀ : ℤ := Int.gcdA p q
  have hbez : p * s₀ - q * r₀ = 1 := by
    have h := Int.gcd_eq_gcd_ab p q; rw [hgcd, Nat.cast_one] at h; dsimp only [r₀, s₀]; linarith
  let r : ℤ := r₀ % p; let s : ℤ := s₀ - (r₀ / p) * q
  have hdet : p * s - q * r = 1 := by
    have hmod : r = r₀ - p * (r₀ / p) := by have := Int.emod_add_mul_ediv r₀ p; linarith
    dsimp only [s]; rw [hmod]; linarith
  have hgcd_rs : Int.gcd r s = 1 := by
    have hd : ((Int.gcd r s : ℕ) : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right r s) p)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left r s) q)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have hr_nn : 0 ≤ r := Int.emod_nonneg r₀ hp
  have hr_lt : r < (p.natAbs : ℤ) := Int.emod_lt r₀ hp
  have hr_abs : r.natAbs < p.natAbs := Int.ofNat_lt.mp (by rwa [Int.natAbs_of_nonneg hr_nn])
  have hr_lt_abs : r < |p| := by rwa [← Int.natCast_natAbs]
  have hs_abs : s.natAbs ≤ q.natAbs := by
    have hq_pos : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
    have hmul : |p| * |s| ≤ |p| * |q| := by
      have hps : |p| * |s| = |q * r + 1| := by rw [← abs_mul, show p * s = q * r + 1 by linarith]
      have htri : |q * r + 1| ≤ |q| * r + 1 :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_one, abs_of_nonneg hr_nn])
      have hrm : r ≤ |p| - 1 := by omega
      nlinarith
    exact Int.ofNat_le.mp (by
      simpa [Int.natCast_natAbs] using le_of_mul_le_mul_left hmul (abs_pos.mpr hp))
  exact ⟨⟨(r, s), hgcd_rs⟩, by rw [fareyGraph_adj]; simp [hdet],
    Nat.add_lt_add_of_lt_of_le hr_abs hs_abs⟩

/-- Under standard Lean axioms, connectivity of the Farey graph `fareyGraph` via Euclidean descent
on
`u.1.1.natAbs + u.1.2.natAbs`. -/
theorem connected_fareyGraph : fareyGraph.Connected := by
  let e₀ : PrimitiveSlope := ⟨(1, 0), by decide⟩
  let e₁ : PrimitiveSlope := ⟨(0, 1), by decide⟩
  have hreach : ∀ n : ℕ, ∀ u : PrimitiveSlope, u.val.1.natAbs + u.val.2.natAbs ≤ n →
      fareyGraph.Reachable u e₀ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨⟨p, q⟩, hgcd⟩ hle
      by_cases hq : q = 0
      · subst hq
        rcases Int.natAbs_eq_iff.mp (by simpa using hgcd : p.natAbs = 1) with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact (show fareyGraph.Adj ⟨(-1, 0), hgcd⟩ e₁ by simp [e₁]).reachable.trans
            (show fareyGraph.Adj e₁ e₀ by simp [e₀, e₁]).reachable
      · by_cases hp : p = 0
        · subst hp
          have hqabs : |q| = 1 := by
            rw [← Int.natCast_natAbs, (by simpa using hgcd : q.natAbs = 1)]; rfl
          exact (show fareyGraph.Adj ⟨(0, q), hgcd⟩ e₀ by simpa [e₀] using hqabs).reachable
        · obtain ⟨w, hadj, hlt⟩ := exists_smaller_farey_neighbor hgcd hp hq
          exact hadj.reachable.trans (ih _ (lt_of_lt_of_le hlt hle) w le_rfl)
  exact @SimpleGraph.Connected.mk _ _
    (fun u w ↦ (hreach _ u le_rfl).trans (hreach _ w le_rfl).symm) ⟨e₀⟩

private noncomputable def primitiveSlopeGL (v : PrimitiveSlope) : GL (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.mk'' !![v.val.1, -Int.gcdB v.val.1 v.val.2; v.val.2, Int.gcdA v.val.1
      v.val.2] <|
    by
      have h := Int.gcd_eq_gcd_ab v.val.1 v.val.2; rw [v.property, Nat.cast_one] at h
      rw [Matrix.det_fin_two_of,
        show v.val.1 * Int.gcdA v.val.1 v.val.2 - (-Int.gcdB v.val.1 v.val.2) * v.val.2 =
            1 by linarith]
      exact isUnit_one

private lemma torusHomeomorph_image_meridian_eq {A : GL (Fin 2) ℤ} {p q : ℤ}
    (h0 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = p)
    (h1 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = q) :
    A.torusHomeomorph '' torusMeridianCurve = Set.range (fun a : Circle ↦ (a ^ p, a ^ q)) := by
  ext z; simp only [mem_image, mem_torusMeridianCurve_iff, mem_range]
  exact ⟨fun ⟨⟨a, _⟩, hb, hz⟩ ↦ ⟨a, by
      subst hb; rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply, h0, h1]; simp⟩,
    fun ⟨a, hz⟩ ↦ ⟨(a, 1), rfl, by
      rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply, h0, h1]; simp⟩⟩

private lemma torusHomeomorph_image_longitude_eq {A : GL (Fin 2) ℤ} {p q : ℤ}
    (h0 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p)
    (h1 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q) :
    A.torusHomeomorph '' torusLongitudeCurve = Set.range (fun b : Circle ↦ (b ^ p, b ^ q)) := by
  ext z; simp only [mem_image, mem_torusLongitudeCurve_iff, mem_range]
  exact ⟨fun ⟨⟨_, b⟩, ha, hz⟩ ↦ ⟨b, by
      subst ha; rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply, h0, h1]; simp⟩,
    fun ⟨b, hz⟩ ↦ ⟨(1, b), rfl, by
      rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply, h0, h1]; simp⟩⟩

/-- The linear torus curve $\{(a^p, a^q) \mid a \in S^1\}$ of primitive slope `v = (p, q)`. -/
noncomputable def torusLinearCurve (v : PrimitiveSlope) : Set (Circle × Circle) :=
  Set.range (fun a : Circle ↦ (a ^ v.val.1, a ^ v.val.2))

/-- Definitional unfolding of `torusLinearCurve`. -/
theorem torusLinearCurve_def (v : PrimitiveSlope) :
    torusLinearCurve v = Set.range (fun a : Circle ↦ (a ^ v.val.1, a ^ v.val.2)) := rfl

/-- Membership characterization for `torusLinearCurve`. -/
@[grind =] theorem mem_torusLinearCurve_iff {v : PrimitiveSlope} {p : Circle × Circle} :
    p ∈ torusLinearCurve v ↔ ∃ a : Circle, (a ^ v.val.1, a ^ v.val.2) = p := Iff.rfl

/-- Every primitive-slope linear torus curve is an essential simple closed curve. -/
theorem isEssentialSimpleClosedCurve_torusLinearCurve (v : PrimitiveSlope) :
    IsEssentialSimpleClosedCurve (torusLinearCurve v) := by
  have h0 : (primitiveSlopeGL v : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = v.val.1 := by
    simp [primitiveSlopeGL]
  have h1 : (primitiveSlopeGL v : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v.val.2 := by
    simp [primitiveSlopeGL]
  rw [torusLinearCurve, ← torusHomeomorph_image_meridian_eq h0 h1]
  exact isEssentialSimpleClosedCurve_torusMeridianCurve.image _

/-- The ambient-isotopy class of the linear essential simple closed curve of primitive slope
`v = (p, q)` on `Circle × Circle`. -/
noncomputable def torusLinearCurveClass (v : PrimitiveSlope) :
    EssentialCurveClass (Circle × Circle) :=
  EssentialCurveClass.mk (torusLinearCurve v) (isEssentialSimpleClosedCurve_torusLinearCurve v)

/-- Definitional unfolding of `torusLinearCurveClass`. -/
theorem torusLinearCurveClass_def (v : PrimitiveSlope) :
    torusLinearCurveClass v =
      EssentialCurveClass.mk (torusLinearCurve v)
        (isEssentialSimpleClosedCurve_torusLinearCurve v) := rfl

/-- Any `GL (Fin 2) ℤ` matrix whose first column is `v` sends `torusMeridianClass` to
`torusLinearCurveClass v`. -/
theorem torusLinearCurveClass_eq_congr {v : PrimitiveSlope} (A : GL (Fin 2) ℤ)
    (h0 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = v.val.1)
    (h1 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v.val.2) :
    EssentialCurveClass.congr A.torusHomeomorph torusMeridianClass = torusLinearCurveClass v := by
  rw [torusMeridianClass, torusLinearCurveClass, EssentialCurveClass.congr_mk,
    EssentialCurveClass.mk_eq_mk_iff, torusHomeomorph_image_meridian_eq h0 h1]
  exact .refl _

/-- Adjacent primitive slopes in the Farey graph represent torus curves of geometric intersection
number `1`. -/
theorem geomIntersectionNum_torusLinearCurveClass_eq_one {u w : PrimitiveSlope}
    (hadj : fareyGraph.Adj u w) :
    geomIntersectionNum (torusLinearCurveClass u) (torusLinearCurveClass w) = 1 := by
  let A : GL (Fin 2) ℤ :=
      Matrix.GeneralLinearGroup.mk'' !![u.val.1, w.val.1; u.val.2, w.val.2] <| by
    rw [Matrix.det_fin_two_of, Int.isUnit_iff_abs_eq]
    rw [fareyGraph_adj] at hadj; simpa [mul_comm] using hadj
  have hu : EssentialCurveClass.congr A.torusHomeomorph torusMeridianClass =
      torusLinearCurveClass u :=
    torusLinearCurveClass_eq_congr A (by simp [A]) (by simp [A])
  have hw : EssentialCurveClass.congr A.torusHomeomorph torusLongitudeClass =
      torusLinearCurveClass w := by
    have hw0 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = w.val.1 := by simp [A]
    have hw1 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = w.val.2 := by simp [A]
    rw [torusLongitudeClass, torusLinearCurveClass, EssentialCurveClass.congr_mk,
      EssentialCurveClass.mk_eq_mk_iff, torusHomeomorph_image_longitude_eq hw0 hw1]
    exact .refl _
  rw [← hu, ← hw, geomIntersectionNum_congr]
  exact geomIntersectionNum_torusMeridian_torusLongitude

/-! ### 3. Sharpness Counterexamples -/

/-- Sharpness of $S$-moves: if `P` is a singleton pants decomposition `{α}` and `α` admits a dual
curve `δ` of geometric intersection number `1`, then `P` has no incident edge in
`pantsAMoveGraph X`. -/
theorem not_isPantsAMove_left_of_exists_geomIntersectionNum_one {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} {α : EssentialCurveClass X} (hP : P.val = {α})
    (hdual : ∃ δ : EssentialCurveClass X, geomIntersectionNum α δ = 1) :
    ¬ (pantsAMoveGraph X).Adj P Q := by
  rw [pantsAMoveGraph_adj, isPantsAMove_iff]
  let _ := Classical.decEq (EssentialCurveClass X)
  rintro ⟨α', hα', _, _, _, _, _, hnoα, _⟩
  have hαeq : α' = α := Finset.mem_singleton.mp (hP ▸ hα'); subst hαeq
  obtain ⟨δ, hδ⟩ := hdual
  have hins : insert δ (P.val.erase α') = ({δ} : Finset (EssentialCurveClass X)) := by
    ext x; simp [hP]
  exact hnoα δ (hins ▸ isDisjointCurveSystem_singleton δ) hδ

/-- Sharpness of including $S$-moves for pants-graph connectivity: if `P.1 = {α}`, `Q ≠ P`, and
`α` admits a dual curve `δ` with `geomIntersectionNum α δ = 1`, then `pantsAMoveGraph X` is
disconnected. -/
theorem not_connected_pantsAMoveGraph_of_singleton_and_dual {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} {α : EssentialCurveClass X} (hP : P.val = {α}) (hPQ : Q ≠ P)
    (hdual : ∃ δ : EssentialCurveClass X, geomIntersectionNum α δ = 1) :
    ¬ (pantsAMoveGraph X).Connected := by
  intro hconn; obtain ⟨w⟩ := hconn.preconnected P Q
  cases w with
  | nil => exact hPQ rfl
  | cons hadj _ => exact not_isPantsAMove_left_of_exists_geomIntersectionNum_one hP hdual hadj

private lemma exists_fiber_subset_of_isConnected {C : Set (Σ _ : ℕ, Circle × Circle)}
    (hC : IsConnected C) : ∃ n : ℕ, ∀ p ∈ C, p.1 = n := by
  obtain ⟨p₀, hp₀⟩ := hC.nonempty; refine ⟨p₀.1, fun p hp ↦ ?_⟩
  let U : Set (Σ _ : ℕ, Circle × Circle) := {q | q.1 = p₀.1}
  have hUo : IsOpen U := isOpen_sigma_iff.mpr fun k ↦ by
    by_cases hk : k = p₀.1
    · convert isOpen_univ; ext x; simp [U, hk]
    · convert isOpen_empty; ext x; simp [U, hk]
  have hUco : IsOpen Uᶜ := isOpen_sigma_iff.mpr fun k ↦ by
    by_cases hk : k = p₀.1
    · convert isOpen_empty; ext x; simp [U, hk]
    · convert isOpen_univ; ext x; simp [U, hk]
  have hsub : C ⊆ U := by
    by_contra hnot
    obtain ⟨_, _, h1, h2⟩ := hC.isPreconnected U Uᶜ hUo hUco (fun _ _ ↦ em _)
      ⟨p₀, hp₀, rfl⟩ (Set.not_subset.mp hnot)
    exact h2 h1
  exact hsub hp

private lemma isEssentialSimpleClosedCurve_sigma_torusMeridian (n : ℕ) :
    IsEssentialSimpleClosedCurve
      ((fun p : Circle × Circle ↦ (⟨n, p⟩ : Σ _ : ℕ, Circle × Circle)) ''
        torusMeridianCurve) := by
  let ι : Circle × Circle → Σ _ : ℕ, Circle × Circle := @Sigma.mk ℕ (fun _ ↦ Circle × Circle) n
  have hι : Continuous ι := @continuous_sigmaMk ℕ (fun _ ↦ Circle × Circle) _ n
  let proj : C(Σ _ : ℕ, Circle × Circle, Circle × Circle) :=
    ⟨Sigma.snd, continuous_sigma_iff.mpr fun _ ↦ continuous_id⟩
  have hproj_mem (q : (ι '' torusMeridianCurve : Set (Σ _ : ℕ, Circle × Circle))) :
      proj q.val ∈ torusMeridianCurve := by
    obtain ⟨x, hx, hxq⟩ := q.property; rwa [show proj q.val = x by rw [← hxq]; rfl]
  let e : torusMeridianCurve ≃ₜ (ι '' torusMeridianCurve : Set (Σ _ : ℕ, Circle × Circle)) :=
    ⟨⟨fun p ↦ ⟨ι p.val, ⟨p.val, p.property, rfl⟩⟩, fun q ↦ ⟨proj q.val, hproj_mem q⟩, fun _ ↦ rfl,
      fun ⟨q, x, _, hxq⟩ ↦ Subtype.ext (by change ι (proj q) = q; rw [← hxq]; rfl)⟩,
      Continuous.subtype_mk (hι.comp continuous_subtypeVal) _,
      Continuous.subtype_mk (proj.continuous.comp continuous_subtypeVal) hproj_mem⟩
  refine ⟨by obtain ⟨φ⟩ := isEssentialSimpleClosedCurve_torusMeridianCurve.1; exact ⟨φ.trans e⟩, ?_⟩
  rintro ⟨x, ⟨H⟩⟩
  refine isEssentialSimpleClosedCurve_torusMeridianCurve.2
    ⟨proj x, ⟨⟨⟨fun p ↦ proj (H (p.1, e p.2)), by fun_prop⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩⟩
  · change proj (H (0, e p)) = p.val; rw [H.apply_zero]; rfl
  · change proj (H (1, e p)) = proj x; rw [H.apply_one]; rfl

/-- Compactness/finite-type sharpness counterexample: the countable disjoint union of tori
`Σ _ : ℕ, Circle × Circle` admits no finite maximal disjoint curve system (pants decomposition). -/
theorem isEmpty_pantsDecomposition_sigma_torus :
    IsEmpty (PantsDecomposition (Σ _ : ℕ, Circle × Circle)) := by
  classical
  refine ⟨fun ⟨P, ⟨rep, hrep, hdisj⟩, hPmax⟩ ↦ ?_⟩
  have hfiber (α : P) : ∃ n : ℕ, ∀ p ∈ rep α, p.1 = n :=
    exists_fiber_subset_of_isConnected (hrep α).choose.1.isConnected
  choose fib hfib using hfiber
  let N : ℕ := 1 + P.attach.sum (fun α ↦ fib α)
  have hN_ne (α : P) : fib α ≠ N := by
    have hle := Finset.single_le_sum (f := fun β : P ↦ fib β) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_attach P α)
    omega
  let CN : Set (Σ _ : ℕ, Circle × Circle) :=
    (fun p : Circle × Circle ↦ (⟨N, p⟩ : Σ _ : ℕ, Circle × Circle)) '' torusMeridianCurve
  have hCN : IsEssentialSimpleClosedCurve CN :=
    isEssentialSimpleClosedCurve_sigma_torusMeridian N
  let γN : EssentialCurveClass (Σ _ : ℕ, Circle × Circle) := EssentialCurveClass.mk CN hCN
  have hγN_notMem : γN ∉ P := by
    intro hmem
    obtain ⟨hC, hm⟩ := hrep ⟨γN, hmem⟩
    obtain ⟨Φ, hΦ⟩ := EssentialCurveClass.mk_eq_mk_iff.mp (hm : EssentialCurveClass.mk _ hC = _)
    obtain ⟨p₀, hp₀⟩ := hC.1.nonempty
    have hconn : IsConnected (Set.range (fun t : I ↦ Φ.toContinuousMap (t, p₀))) :=
      isConnected_range (Φ.toContinuousMap.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨k, hk⟩ := exists_fiber_subset_of_isConnected hconn
    have hk0 : p₀.1 = k := by have h := hk _ ⟨0, rfl⟩; dsimp only at h; rwa [Φ.map_zero_left] at h
    have hk1 : (Φ.finalHomeomorph p₀).1 = k :=
      hk _ ⟨1, by rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply]⟩
    obtain ⟨_, _, hEq⟩ : Φ.finalHomeomorph p₀ ∈ CN := hΦ ▸ ⟨p₀, hp₀, rfl⟩
    exact hN_ne ⟨γN, hmem⟩ ((hfib ⟨γN, hmem⟩ p₀ hp₀).symm.trans
      (hk0.trans (hk1.symm.trans (congrArg Sigma.fst hEq.symm))))
  let Q : Finset (EssentialCurveClass (Σ _ : ℕ, Circle × Circle)) := insert γN P
  have hQdisj : IsDisjointCurveSystem Q := by
    let repQ : Q → Set (Σ _ : ℕ, Circle × Circle) := fun α ↦
      if h : α.val ∈ P then rep ⟨α.val, h⟩ else CN
    refine ⟨repQ, fun α ↦ ?_, fun α β hne ↦ ?_⟩
    · by_cases h : α.val ∈ P
      · simp only [repQ, dite_eq_left, h]; exact hrep ⟨α.val, h⟩
      · simp only [repQ, h, ↓reduceDIte]
        exact ⟨hCN, ((Finset.mem_insert.mp α.property).resolve_right h).symm⟩
    · by_cases hα : α.val ∈ P <;> by_cases hβ : β.val ∈ P
      · simp only [repQ, dite_eq_left, hα, hβ]
        exact hdisj (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : P → _) h)))
      · simp only [repQ, hα, hβ, ↓reduceDIte]; rw [Set.disjoint_left]
        rintro p hp1 ⟨_, _, hp2⟩
        exact hN_ne ⟨α.val, hα⟩ ((hfib ⟨α.val, hα⟩ p hp1).symm.trans (congrArg Sigma.fst hp2.symm))
      · simp only [repQ, hα, hβ, ↓reduceDIte]; rw [Set.disjoint_left]
        rintro p ⟨_, _, hp1⟩ hp2
        exact hN_ne ⟨β.val, hβ⟩ ((hfib ⟨β.val, hβ⟩ p hp2).symm.trans (congrArg Sigma.fst hp1.symm))
      · exact (hne (Subtype.ext (((Finset.mem_insert.mp α.property).resolve_right hα).trans
          ((Finset.mem_insert.mp β.property).resolve_right hβ).symm))).elim
  exact hγN_notMem ((hPmax Q hQdisj (Finset.subset_insert γN P)) ▸ Finset.mem_insert_self γN P)

/-- Compactness/finite-type sharpness counterexample: the Hatcher--Thurston pants graph of the
non-compact surface `Σ _ : ℕ, Circle × Circle` is not connected (its vertex set is empty). -/
theorem not_connected_pantsGraph_sigma_torus :
    ¬ (pantsGraph (Σ _ : ℕ, Circle × Circle)).Connected :=
  fun h ↦ isEmpty_pantsDecomposition_sigma_torus.false h.nonempty.some

end BaseCasesAndSharpness

end TopologicalSpace
