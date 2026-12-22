module

public import PaperLib.Geometry.Metric.PseudometricBetweenness
public import PaperLib.Geometry.Metric.MetricBetweenness
public import PaperLib.Geometry.Metric.ComparisonAngle.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Axiomatic Angle Spaces, Strong Betweenness, and Conformal Embeddings

Axiomatic theory of *strong betweenness* (Hashimoto 1958; Menger 1931) and *angle spaces*
(Menger 1931) on arbitrary types `V`, together with metric and inner-product realizations and the
angle-space inscribed square problem:

1. **Collinearity and strong betweenness**: `Metric.CollinearBetween` with its permutation lemmas
   (`symm_left`, `symm_right`, `perm_132`, `perm_213`, `perm_231`, `perm_312`, `perm_321`),
   `Metric.IsStrongBetweenness` extending `Metric.IsPseudometricBetweenness` with Hashimoto's
   inner four-point transitivity `inner_trans` and unique-line transitivity `strong_trans`, the
   four-cycle obstruction `Metric.IsStrongBetweenness.not_isBetweennessFourCycle`, and the
   realization `Metric.isStrongBetweenness_strictBetween_of_comparisonAngle_eq` (with global
   instance `Metric.instIsStrongBetweennessStrictBetween` on real inner product spaces).
2. **Angle functions and angle spaces**: `Metric.IsAngleFunction` with projections (`nonneg`,
   `le_pi`, `comm`, `eq_zero_iff`, `eq_pi_iff`, `sin_pos_of_not_collinear`, `first_collinearity`),
   `Metric.AngleSpace`, and structural predicates `AngleSpace.Collinear`, `AngleSpace.IsTrivial`,
   `AngleSpace.IsNonTrivial`, `AngleSpace.IsNonDegeneratePolygon`, `AngleSpace.IsEuclidean`,
   `AngleSpace.IsEuclideanCompatibleDist`, `AngleSpace.IsEuclideanCompatibleMetric`,
   `AngleSpace.IsConformalMap`, and `AngleSpace.IsConformalEmbedding`.
3. **Canonical models and the angle-space inscribed square conjecture**:
   `Metric.AngleSpace.ofMetricSpace` (with `Metric.isEuclideanCompatibleMetric_ofMetricSpace`),
   `Metric.AngleSpace.ofInnerProductSpace` (with `Metric.isEuclidean_ofInnerProductSpace` and
   `Metric.isEuclideanCompatibleMetric_ofInnerProductSpace`), `Metric.unitCircleAngleSpace`
   (together with `Metric.inscribedSquare_unitCircleAngleSpace`), and the open conjecture
   definition `Metric.InscribedSquareAngleConjecture`.

## Main declarations

* `Metric.CollinearBetween`, `Metric.collinearBetween_def`, `Metric.collinearBetween_iff`,
  `Metric.CollinearBetween.symm_left`, `Metric.CollinearBetween.symm_right`,
  `Metric.CollinearBetween.perm_132`, `Metric.CollinearBetween.perm_213`,
  `Metric.CollinearBetween.perm_231`, `Metric.CollinearBetween.perm_312`,
  `Metric.CollinearBetween.perm_321`.
* `Metric.IsStrongBetweenness`, `Metric.IsStrongBetweenness.not_isBetweennessFourCycle`,
  `Metric.isStrongBetweenness_strictBetween_of_comparisonAngle_eq`,
  `Metric.instIsStrongBetweennessStrictBetween`.
* `Metric.IsAngleFunction`, `Metric.isAngleFunction_def`, `Metric.isAngleFunction_iff`,
  `Metric.IsAngleFunction.nonneg`, `Metric.IsAngleFunction.le_pi`,
  `Metric.IsAngleFunction.comm`, `Metric.IsAngleFunction.eq_zero_iff`,
  `Metric.IsAngleFunction.eq_pi_iff`, `Metric.IsAngleFunction.sin_pos_of_not_collinear`,
  `Metric.IsAngleFunction.first_collinearity`.
* `Metric.AngleSpace`, `Metric.AngleSpace.Collinear`, `Metric.AngleSpace.Collinear.symm_left`,
  `Metric.AngleSpace.Collinear.symm_right`, `Metric.AngleSpace.Collinear.perm_132`,
  `Metric.AngleSpace.Collinear.perm_213`, `Metric.AngleSpace.Collinear.perm_231`,
  `Metric.AngleSpace.Collinear.perm_312`, `Metric.AngleSpace.Collinear.perm_321`,
  `Metric.AngleSpace.Collinear.pairwise_ne`, `Metric.AngleSpace.IsTrivial`,
  `Metric.AngleSpace.IsNonTrivial`, `Metric.AngleSpace.IsNonDegeneratePolygon`,
  `Metric.AngleSpace.IsEuclidean`, `Metric.AngleSpace.IsEuclideanCompatibleDist`,
  `Metric.AngleSpace.IsEuclideanCompatibleMetric`, `Metric.AngleSpace.IsConformalMap`,
  `Metric.AngleSpace.IsConformalEmbedding`, `Metric.AngleSpace.pullback`,
  `Metric.AngleSpace.subtype`.
* `Metric.AngleSpace.ofMetricSpace`, `Metric.isEuclideanCompatibleMetric_ofMetricSpace`,
  `Metric.AngleSpace.ofInnerProductSpace`, `Metric.isEuclidean_ofInnerProductSpace`,
  `Metric.isEuclideanCompatibleMetric_ofInnerProductSpace`, `Metric.unitCircleAngleSpace`,
  `Metric.inscribedSquare_unitCircleAngleSpace`, `Metric.InscribedSquareAngleConjecture`.

## References

* Luis Felipe Prieto-Martínez, *A solution to two old problems by Menger concerning angle
  spaces*, arXiv:2011.12152 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Metric

/-! ### Collinearity and Strong Betweenness -/

section StrongBetweenness

/-- Three points `a, b, c` are *collinear* with respect to a ternary betweenness relation `B` if
one of the three lies between the other two: `B b a c ∨ B a b c ∨ B a c b`. -/
def CollinearBetween {V : Type*} (B : V → V → V → Prop) (a b c : V) : Prop :=
  B b a c ∨ B a b c ∨ B a c b

/-- Unfolding characterization of `Metric.CollinearBetween`. -/
theorem collinearBetween_def {V : Type*} (B : V → V → V → Prop) (a b c : V) :
    CollinearBetween B a b c ↔ B b a c ∨ B a b c ∨ B a c b := Iff.rfl

/-- Simplification equivalence for `Metric.CollinearBetween`. -/
@[simp, grind =]
theorem collinearBetween_iff {V : Type*} {B : V → V → V → Prop} {a b c : V} :
    CollinearBetween B a b c ↔ B b a c ∨ B a b c ∨ B a c b := Iff.rfl

/-- Swapping the first two arguments preserves `Metric.CollinearBetween`. -/
theorem CollinearBetween.symm_left {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    CollinearBetween B b a c := by
  rcases h with hbac | habc | hacb
  · exact Or.inr (Or.inl hbac)
  · exact Or.inl habc
  · exact Or.inr (Or.inr (IsPseudometricBetweenness.symm hacb))

/-- Swapping the last two arguments preserves `Metric.CollinearBetween`. -/
theorem CollinearBetween.symm_right {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    CollinearBetween B a c b := by
  rcases h with hbac | habc | hacb
  · exact Or.inl (IsPseudometricBetweenness.symm hbac)
  · exact Or.inr (Or.inr habc)
  · exact Or.inr (Or.inl hacb)

/-- Transposition `(1 3 2)` of `Metric.CollinearBetween`. -/
theorem CollinearBetween.perm_132 {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    CollinearBetween B a c b :=
  h.symm_right

/-- Transposition `(2 1 3)` of `Metric.CollinearBetween`. -/
theorem CollinearBetween.perm_213 {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    CollinearBetween B b a c :=
  h.symm_left

/-- Cyclic permutation `(2 3 1)` of `Metric.CollinearBetween`. -/
theorem CollinearBetween.perm_231 {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    CollinearBetween B b c a :=
  h.symm_left.symm_right

/-- Cyclic permutation `(3 1 2)` of `Metric.CollinearBetween`. -/
theorem CollinearBetween.perm_312 {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    CollinearBetween B c a b :=
  h.symm_right.symm_left

/-- Reversal `(3 2 1)` of `Metric.CollinearBetween`. -/
theorem CollinearBetween.perm_321 {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    CollinearBetween B c b a :=
  h.symm_left.symm_right.symm_left

/-- Any three points satisfying `Metric.CollinearBetween` under a pseudometric betweenness are
pairwise distinct. -/
theorem CollinearBetween.pairwise_ne {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (h : CollinearBetween B a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  rcases h with hbac | habc | hacb
  · obtain ⟨hba, hac, hbc⟩ := IsPseudometricBetweenness.ne_of_rel hbac
    exact ⟨hba.symm, hbc, hac⟩
  · exact IsPseudometricBetweenness.ne_of_rel habc
  · obtain ⟨hac, hcb, hab⟩ := IsPseudometricBetweenness.ne_of_rel hacb
    exact ⟨hab, hcb.symm, hac⟩

/-- Axiomatic *strong betweenness* (Hashimoto 1958; Menger 1931): a pseudometric betweenness `B`
satisfying inner four-point transitivity `B a b c → B b c d → B a b d ∧ B a c d` together with
unique-line transitivity: whenever two collinear triples `{p₁, p₂, p₃}` and `{q₁, q₂, q₃}` share
two distinct points `u ≠ v`, every triple of distinct points in `{p₁, p₂, p₃, q₁, q₂, q₃}` is
collinear. -/
class IsStrongBetweenness {V : Type*} (B : V → V → V → Prop) : Prop
    extends IsPseudometricBetweenness B where
  /-- Inner four-point transitivity: `B a b c` and `B b c d` imply `B a b d` and `B a c d`. -/
  inner_trans {a b c d : V} : B a b c → B b c d → B a b d ∧ B a c d
  /-- Unique-line transitivity across two collinear triples sharing two distinct points. -/
  strong_trans {p₁ p₂ p₃ q₁ q₂ q₃ : V} : B p₁ p₂ p₃ → B q₁ q₂ q₃ →
    ∀ u v, u ≠ v → u ∈ ({p₁, p₂, p₃} : Set V) → u ∈ ({q₁, q₂, q₃} : Set V) →
      v ∈ ({p₁, p₂, p₃} : Set V) → v ∈ ({q₁, q₂, q₃} : Set V) →
      ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        x ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set V) →
        y ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set V) →
        z ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set V) →
        CollinearBetween B x y z

/-- No strong betweenness admits a four-point betweenness cycle. -/
theorem IsStrongBetweenness.not_isBetweennessFourCycle {V : Type*} {B : V → V → V → Prop}
    [IsStrongBetweenness B] {a b c d : V} :
    ¬ IsBetweennessFourCycle B a b c d := by
  rintro ⟨habc, hbcd, hcda, _⟩
  have hacd : B a c d := (IsStrongBetweenness.inner_trans habc hbcd).2
  exact IsPseudometricBetweenness.not_swap_left hcda (IsPseudometricBetweenness.symm hacd)

private lemma collinearBetween_strictBetween_iff_comparisonAngle {X : Type*} [MetricSpace X]
    {u a b : X} (hua : a ≠ u) (hub : b ≠ u) (hab : a ≠ b) :
    CollinearBetween (StrictBetween (V := X)) u a b ↔
      comparisonAngle u a b = 0 ∨ comparisonAngle u a b = Real.pi := by
  rw [collinearBetween_iff, comparisonAngle_eq_zero_iff hua hub,
    comparisonAngle_eq_pi_iff hua hub]
  constructor
  · rintro (haub | huab | huba)
    · exact Or.inr haub.2.2.2.symm
    · refine Or.inl ?_
      have hd : dist u a + dist a b = dist u b := huab.2.2.2
      have hsub : dist u a - dist u b = -dist a b := by linarith
      rw [hsub, abs_of_nonpos (by linarith [dist_nonneg (x := a) (y := b)]), neg_neg]
    · refine Or.inl ?_
      have hd : dist u b + dist b a = dist u a := huba.2.2.2
      have hsub : dist u a - dist u b = dist a b := by rw [dist_comm a b]; linarith
      rw [hsub, abs_of_nonneg dist_nonneg]
  · rintro (h0 | hpi)
    · rcases le_or_gt (dist u a) (dist u b) with hle | hgt
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h0
        exact Or.inr (Or.inl ⟨hua.symm, hab, hub.symm, by linarith⟩)
      · rw [abs_of_pos (sub_pos.mpr hgt)] at h0
        refine Or.inr (Or.inr ⟨hub.symm, hab.symm, hua.symm, ?_⟩)
        rw [dist_comm b a]; linarith
    · exact Or.inl ⟨hua, hub.symm, hab, hpi.symm⟩

private lemma collinearBetween_of_mem_triple_strictBetween {X : Type*} [MetricSpace X]
    {r₁ r₂ r₃ a b c : X} (hr : StrictBetween r₁ r₂ r₃)
    (ha : a ∈ ({r₁, r₂, r₃} : Set X)) (hb : b ∈ ({r₁, r₂, r₃} : Set X))
    (hc : c ∈ ({r₁, r₂, r₃} : Set X)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    CollinearBetween (StrictBetween (V := X)) a b c := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | exact Or.inr (Or.inl hr)
    | exact Or.inr (Or.inl hr.symm)
    | exact Or.inl hr
    | exact Or.inl hr.symm
    | exact Or.inr (Or.inr hr)
    | exact Or.inr (Or.inr hr.symm)

private lemma strictBetween_inner_trans_of_comparisonAngle_eq {X : Type*} [MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d)
    {a b c d : X} (habc : StrictBetween a b c) (hbcd : StrictBetween b c d) :
    StrictBetween a b d ∧ StrictBetween a c d := by
  obtain ⟨hab, hbc, hac, hd1⟩ := habc
  have hcd := hbcd.2.1
  have hbd := hbcd.2.2.1
  have hd2 := hbcd.2.2.2
  have hang : comparisonAngle b a c = comparisonAngle b a d := hcol a b c d hab hbcd
  have hpi : comparisonAngle b a c = Real.pi :=
    (comparisonAngle_eq_pi_iff hab hbc.symm).mpr hd1.symm
  have hd_abd : dist a d = dist a b + dist b d :=
    (comparisonAngle_eq_pi_iff hab hbd.symm).mp (hang.symm.trans hpi)
  have had : a ≠ d := dist_pos.mp (by linarith [dist_pos.mpr hab, dist_pos.mpr hbd])
  exact ⟨⟨hab, hbd, had, hd_abd.symm⟩, ⟨hac, hcd, had, by linarith⟩⟩

private lemma collinearBetween_on_ray_intersection {X : Type*} [MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d)
    {u v p q : X} (huv : u ≠ v) (hup : u ≠ p) (hvp : v ≠ p) (huq : u ≠ q) (hvq : v ≠ q)
    (hpq : p ≠ q) (hp_col : CollinearBetween (StrictBetween (V := X)) u p v)
    (hq_col : CollinearBetween (StrictBetween (V := X)) u q v) :
    CollinearBetween (StrictBetween (V := X)) u p q := by
  rw [collinearBetween_strictBetween_iff_comparisonAngle hup.symm huq.symm hpq]
  have hq_ang := (collinearBetween_strictBetween_iff_comparisonAngle huq.symm huv.symm hvq.symm).mp
    hq_col
  rcases hp_col with hpuv | hupv | huvp
  · have hp_pi : comparisonAngle u p v = Real.pi :=
      (comparisonAngle_eq_pi_iff hup.symm huv.symm).mpr hpuv.2.2.2.symm
    rcases hq_col with hquv | huqv | huvq
    · refine Or.inl ?_
      rw [comparisonAngle_eq_zero_iff hup.symm huq.symm, ← sq_eq_sq₀ dist_nonneg (abs_nonneg _),
        sq_abs]
      have hang : comparisonAngle p q u = comparisonAngle p q v := hcol q p u v hpq.symm hpuv
      have hcos : comparisonCos p q u = comparisonCos p q v := by
        rw [← cos_comparisonAngle, ← cos_comparisonAngle, hang]
      rw [comparisonCos_def, comparisonCos_def] at hcos
      have hpq_pos : 0 < dist p q := dist_pos.mpr hpq
      have hpu_pos : 0 < dist p u := dist_pos.mpr hup.symm
      have hpv_pos : 0 < dist p v := dist_pos.mpr hvp.symm
      have huv_ne : dist u v ≠ 0 := (dist_pos.mpr huv).ne'
      have hden1 : 2 * dist p q * dist p u ≠ 0 := by positivity
      have hden2 : 2 * dist p q * dist p v ≠ 0 := by positivity
      rw [div_eq_div_iff hden1 hden2] at hcos
      have hcos' : (dist p q ^ 2 + dist p u ^ 2 - dist q u ^ 2) * dist p v =
          (dist p q ^ 2 + dist p v ^ 2 - dist q v ^ 2) * dist p u := by
        have hfac : (2 * dist p q) *
            ((dist p q ^ 2 + dist p u ^ 2 - dist q u ^ 2) * dist p v -
              (dist p q ^ 2 + dist p v ^ 2 - dist q v ^ 2) * dist p u) = 0 := by
          linear_combination hcos
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by positivity))
      rw [← hpuv.2.2.2, ← hquv.2.2.2] at hcos'
      have hmul : dist u v * (dist p q ^ 2 - (dist p u - dist q u) ^ 2) = 0 := by
        linear_combination hcos'
      have hzero : dist p q ^ 2 - (dist p u - dist q u) ^ 2 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left huv_ne
      rw [dist_comm u p, dist_comm u q]
      linarith
    · exact Or.inr ((hcol p u q v hup.symm huqv).trans hp_pi)
    · exact Or.inr ((hcol p u v q hup.symm huvq).symm.trans hp_pi)
  · have hang : comparisonAngle u p q = comparisonAngle u q v := by
      rw [comparisonAngle_comm u p q]
      exact hcol q u p v huq.symm hupv
    simpa [hang] using hq_ang
  · have hang : comparisonAngle u p q = comparisonAngle u q v := by
      rw [comparisonAngle_comm u p q]
      exact (hcol q u v p huq.symm huvp).symm
    simpa [hang] using hq_ang

/-- In any metric space whose comparison angles are invariant along strict-betweenness rays,
`Metric.StrictBetween` satisfies all axioms of `Metric.IsStrongBetweenness`. -/
theorem isStrongBetweenness_strictBetween_of_comparisonAngle_eq {X : Type*} [MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d) :
    IsStrongBetweenness (StrictBetween (V := X)) where
  inner_trans := strictBetween_inner_trans_of_comparisonAngle_eq hcol
  strong_trans {p₁ p₂ p₃ q₁ q₂ q₃} hp hq u v huv huP huQ hvP hvQ x y z hxy hyz hxz hx hy hz := by
    by_cases hxyzP : x ∈ ({p₁, p₂, p₃} : Set X) ∧ y ∈ ({p₁, p₂, p₃} : Set X) ∧
        z ∈ ({p₁, p₂, p₃} : Set X)
    · exact collinearBetween_of_mem_triple_strictBetween hp hxyzP.1 hxyzP.2.1 hxyzP.2.2 hxy hyz hxz
    by_cases hxyzQ : x ∈ ({q₁, q₂, q₃} : Set X) ∧ y ∈ ({q₁, q₂, q₃} : Set X) ∧
        z ∈ ({q₁, q₂, q₃} : Set X)
    · exact collinearBetween_of_mem_triple_strictBetween hq hxyzQ.1 hxyzQ.2.1 hxyzQ.2.2 hxy hyz hxz
    have extract_third : ∀ {r₁ r₂ r₃ : X}, r₁ ≠ r₂ → r₂ ≠ r₃ → r₁ ≠ r₃ →
        u ∈ ({r₁, r₂, r₃} : Set X) → v ∈ ({r₁, r₂, r₃} : Set X) →
        ∃ w ∈ ({r₁, r₂, r₃} : Set X), ∀ t ∈ ({r₁, r₂, r₃} : Set X), t = u ∨ t = v ∨ t = w := by
      intro r₁ r₂ r₃ hr₁₂ hr₂₃ hr₁₃ huR hvR
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huR hvR ⊢
      rcases huR with rfl | rfl | rfl <;> rcases hvR with hvu | hvu | hvu
      · exact absurd hvu.symm huv
      · exact ⟨r₃, Or.inr (Or.inr rfl), fun t ht ↦ by grind⟩
      · exact ⟨r₂, Or.inr (Or.inl rfl), fun t ht ↦ by grind⟩
      · exact ⟨r₃, Or.inr (Or.inr rfl), fun t ht ↦ by grind⟩
      · exact absurd hvu.symm huv
      · exact ⟨r₁, Or.inl rfl, fun t ht ↦ by grind⟩
      · exact ⟨r₂, Or.inr (Or.inl rfl), fun t ht ↦ by grind⟩
      · exact ⟨r₁, Or.inl rfl, fun t ht ↦ by grind⟩
      · exact absurd hvu.symm huv
    obtain ⟨p, hpP, hP_sub⟩ := extract_third hp.1 hp.2.1 hp.2.2.1 huP hvP
    obtain ⟨q, hqQ, hQ_sub⟩ := extract_third hq.1 hq.2.1 hq.2.2.1 huQ hvQ
    have hmem_union : ∀ t ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set X),
        t = u ∨ t = v ∨ t = p ∨ t = q := by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      have htPQ : t ∈ ({p₁, p₂, p₃} : Set X) ∨ t ∈ ({q₁, q₂, q₃} : Set X) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind
      rcases htPQ with htP | htQ
      · rcases hP_sub t htP with rfl | rfl | rfl <;> simp
      · rcases hQ_sub t htQ with rfl | rfl | rfl <;> simp
    have hnot_sub : ∀ {a b c : X}, a ≠ b → b ≠ c → a ≠ c →
        a = u ∨ a = v ∨ a = p ∨ a = q →
        b = u ∨ b = v ∨ b = p ∨ b = q →
        c = u ∨ c = v ∨ c = p ∨ c = q →
        ¬ (a ∈ ({p₁, p₂, p₃} : Set X) ∧ b ∈ ({p₁, p₂, p₃} : Set X) ∧
          c ∈ ({p₁, p₂, p₃} : Set X)) →
        ¬ (a ∈ ({q₁, q₂, q₃} : Set X) ∧ b ∈ ({q₁, q₂, q₃} : Set X) ∧
          c ∈ ({q₁, q₂, q₃} : Set X)) →
        CollinearBetween (StrictBetween (V := X)) a b c := by
      intro a b c hab hbc hac ha4 hb4 hc4 hnP hnQ
      have inP_of_pq : p = q → ∀ t, t = u ∨ t = v ∨ t = p ∨ t = q →
          t ∈ ({p₁, p₂, p₃} : Set X) := by
        rintro rfl t (rfl | rfl | rfl | rfl) <;> assumption
      have inQ_of_pu : p = u → ∀ t, t = u ∨ t = v ∨ t = p ∨ t = q →
          t ∈ ({q₁, q₂, q₃} : Set X) := by
        rintro rfl t (rfl | rfl | rfl | rfl) <;> assumption
      have inQ_of_pv : p = v → ∀ t, t = u ∨ t = v ∨ t = p ∨ t = q →
          t ∈ ({q₁, q₂, q₃} : Set X) := by
        rintro rfl t (rfl | rfl | rfl | rfl) <;> assumption
      have inP_of_qu : q = u → ∀ t, t = u ∨ t = v ∨ t = p ∨ t = q →
          t ∈ ({p₁, p₂, p₃} : Set X) := by
        rintro rfl t (rfl | rfl | rfl | rfl) <;> assumption
      have inP_of_qv : q = v → ∀ t, t = u ∨ t = v ∨ t = p ∨ t = q →
          t ∈ ({p₁, p₂, p₃} : Set X) := by
        rintro rfl t (rfl | rfl | rfl | rfl) <;> assumption
      have hpq : p ≠ q := fun e ↦ hnP ⟨inP_of_pq e a ha4, inP_of_pq e b hb4, inP_of_pq e c hc4⟩
      have hpu : p ≠ u := fun e ↦ hnQ ⟨inQ_of_pu e a ha4, inQ_of_pu e b hb4, inQ_of_pu e c hc4⟩
      have hpv : p ≠ v := fun e ↦ hnQ ⟨inQ_of_pv e a ha4, inQ_of_pv e b hb4, inQ_of_pv e c hc4⟩
      have hqu : q ≠ u := fun e ↦ hnP ⟨inP_of_qu e a ha4, inP_of_qu e b hb4, inP_of_qu e c hc4⟩
      have hqv : q ≠ v := fun e ↦ hnP ⟨inP_of_qv e a ha4, inP_of_qv e b hb4, inP_of_qv e c hc4⟩
      have hp_col_u : CollinearBetween (StrictBetween (V := X)) u p v :=
        collinearBetween_of_mem_triple_strictBetween hp huP hpP hvP hpu.symm hpv huv
      have hq_col_u : CollinearBetween (StrictBetween (V := X)) u q v :=
        collinearBetween_of_mem_triple_strictBetween hq huQ hqQ hvQ hqu.symm hqv huv
      have hupq : CollinearBetween (StrictBetween (V := X)) u p q :=
        collinearBetween_on_ray_intersection hcol huv hpu.symm hpv.symm hqu.symm hqv.symm hpq
          hp_col_u hq_col_u
      have hvpq : CollinearBetween (StrictBetween (V := X)) v p q :=
        collinearBetween_on_ray_intersection hcol huv.symm hpv.symm hpu.symm hqv.symm hqu.symm hpq
          hp_col_u.perm_321 hq_col_u.perm_321
      have memP3 : ∀ x y z : X, x ∈ ({p₁, p₂, p₃} : Set X) → y ∈ ({p₁, p₂, p₃} : Set X) →
          z ∈ ({p₁, p₂, p₃} : Set X) → ¬ (x ∈ ({p₁, p₂, p₃} : Set X) ∧
            y ∈ ({p₁, p₂, p₃} : Set X) ∧ z ∈ ({p₁, p₂, p₃} : Set X)) → False :=
        fun _ _ _ hx hy hz hn ↦ hn ⟨hx, hy, hz⟩
      have memQ3 : ∀ x y z : X, x ∈ ({q₁, q₂, q₃} : Set X) → y ∈ ({q₁, q₂, q₃} : Set X) →
          z ∈ ({q₁, q₂, q₃} : Set X) → ¬ (x ∈ ({q₁, q₂, q₃} : Set X) ∧
            y ∈ ({q₁, q₂, q₃} : Set X) ∧ z ∈ ({q₁, q₂, q₃} : Set X)) → False :=
        fun _ _ _ hx hy hz hn ↦ hn ⟨hx, hy, hz⟩
      rcases ha4 with ha4 | ha4 | ha4 | ha4 <;> rcases hb4 with hb4 | hb4 | hb4 | hb4 <;>
        rcases hc4 with hc4 | hc4 | hc4 | hc4 <;>
        rw [ha4] at hab hac hnP hnQ ⊢ <;>
        rw [hb4] at hab hbc hnP hnQ ⊢ <;>
        rw [hc4] at hbc hac hnP hnQ ⊢ <;>
        first
        | exact absurd rfl hab
        | exact absurd rfl hbc
        | exact absurd rfl hac
        | exact False.elim (memP3 _ _ _ huP hvP hpP hnP)
        | exact False.elim (memP3 _ _ _ huP hpP hvP hnP)
        | exact False.elim (memP3 _ _ _ hvP huP hpP hnP)
        | exact False.elim (memP3 _ _ _ hvP hpP huP hnP)
        | exact False.elim (memP3 _ _ _ hpP huP hvP hnP)
        | exact False.elim (memP3 _ _ _ hpP hvP huP hnP)
        | exact False.elim (memQ3 _ _ _ huQ hvQ hqQ hnQ)
        | exact False.elim (memQ3 _ _ _ huQ hqQ hvQ hnQ)
        | exact False.elim (memQ3 _ _ _ hvQ huQ hqQ hnQ)
        | exact False.elim (memQ3 _ _ _ hvQ hqQ huQ hnQ)
        | exact False.elim (memQ3 _ _ _ hqQ huQ hvQ hnQ)
        | exact False.elim (memQ3 _ _ _ hqQ hvQ huQ hnQ)
        | exact hupq
        | exact hupq.perm_132
        | exact hupq.perm_213
        | exact hupq.perm_231
        | exact hupq.perm_312
        | exact hupq.perm_321
        | exact hvpq
        | exact hvpq.perm_132
        | exact hvpq.perm_213
        | exact hvpq.perm_231
        | exact hvpq.perm_312
        | exact hvpq.perm_321
    exact hnot_sub hxy hyz hxz (hmem_union x hx) (hmem_union y hy) (hmem_union z hz) hxyzP hxyzQ

private lemma innerProductSpace_comparisonAngle_ray_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d : E)
    (_hab : a ≠ b) (hbcd : StrictBetween b c d) :
    comparisonAngle b a c = comparisonAngle b a d := by
  obtain ⟨hbc, hcd, _, hd⟩ := hbcd
  have hpi : comparisonAngle c b d = Real.pi :=
    (comparisonAngle_eq_pi_iff hbc hcd.symm).mpr hd.symm
  rw [comparisonAngle_eq_innerProduct_angle] at hpi
  have hang_pi : EuclideanGeometry.angle b c d = Real.pi := by
    simpa [EuclideanGeometry.angle, vsub_eq_sub] using hpi
  have heq := EuclideanGeometry.angle_eq_angle_of_angle_eq_pi a hang_pi
  rw [comparisonAngle_eq_innerProduct_angle, comparisonAngle_eq_innerProduct_angle]
  simpa [EuclideanGeometry.angle, vsub_eq_sub] using heq

/-- In any real inner product space, strict metric betweenness `Metric.StrictBetween` forms a
strong betweenness (`Metric.IsStrongBetweenness`). -/
instance instIsStrongBetweennessStrictBetween {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsStrongBetweenness (StrictBetween (V := E)) :=
  isStrongBetweenness_strictBetween_of_comparisonAngle_eq innerProductSpace_comparisonAngle_ray_eq

end StrongBetweenness

/-! ### Angle Functions and Angle Spaces -/

section AngleSpaces

/-- Axiomatic *angle function* (Menger 1931) compatible with a ternary betweenness relation `B`:
for every nondegenerate hinge `(a, b, c)` (`a ≠ b` and `c ≠ b`), `ang a b c` lies in `[0, π]`, is
symmetric in `a` and `c`, vanishes iff `a = c ∨ B b a c ∨ B b c a`, equals `π` iff `B a b c`, and
is invariant under extending the ray `bc` to `d` with `B b c d`. -/
def IsAngleFunction {V : Type*} (B : V → V → V → Prop) (ang : V → V → V → ℝ) : Prop :=
  ∀ ⦃a b c : V⦄, a ≠ b → c ≠ b →
    (0 ≤ ang a b c ∧ ang a b c ≤ Real.pi) ∧
    ang a b c = ang c b a ∧
    (ang a b c = 0 ↔ a = c ∨ B b a c ∨ B b c a) ∧
    (ang a b c = Real.pi ↔ B a b c) ∧
    (∀ d : V, B b c d → ang a b c = ang a b d)

/-- Unfolding characterization of `Metric.IsAngleFunction`. -/
theorem isAngleFunction_def {V : Type*} (B : V → V → V → Prop) (ang : V → V → V → ℝ) :
    IsAngleFunction B ang ↔
      ∀ ⦃a b c : V⦄, a ≠ b → c ≠ b →
        (0 ≤ ang a b c ∧ ang a b c ≤ Real.pi) ∧
        ang a b c = ang c b a ∧
        (ang a b c = 0 ↔ a = c ∨ B b a c ∨ B b c a) ∧
        (ang a b c = Real.pi ↔ B a b c) ∧
        (∀ d : V, B b c d → ang a b c = ang a b d) := Iff.rfl

/-- Simplification equivalence for `Metric.IsAngleFunction`. -/
@[simp, grind =]
theorem isAngleFunction_iff {V : Type*} {B : V → V → V → Prop} {ang : V → V → V → ℝ} :
    IsAngleFunction B ang ↔
      ∀ ⦃a b c : V⦄, a ≠ b → c ≠ b →
        (0 ≤ ang a b c ∧ ang a b c ≤ Real.pi) ∧
        ang a b c = ang c b a ∧
        (ang a b c = 0 ↔ a = c ∨ B b a c ∨ B b c a) ∧
        (ang a b c = Real.pi ↔ B a b c) ∧
        (∀ d : V, B b c d → ang a b c = ang a b d) := Iff.rfl

/-- Nonnegativity `0 ≤ ang a b c` for any nondegenerate hinge `a ≠ b`, `c ≠ b`. -/
theorem IsAngleFunction.nonneg {V : Type*} {B : V → V → V → Prop} {ang : V → V → V → ℝ}
    (h : IsAngleFunction B ang) {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) :
    0 ≤ ang a b c :=
  (h hab hcb).1.1

/-- Upper bound `ang a b c ≤ Real.pi` for any nondegenerate hinge `a ≠ b`, `c ≠ b`. -/
theorem IsAngleFunction.le_pi {V : Type*} {B : V → V → V → Prop} {ang : V → V → V → ℝ}
    (h : IsAngleFunction B ang) {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) :
    ang a b c ≤ Real.pi :=
  (h hab hcb).1.2

/-- Symmetry `ang a b c = ang c b a` in the outer legs of a nondegenerate hinge. -/
theorem IsAngleFunction.comm {V : Type*} {B : V → V → V → Prop} {ang : V → V → V → ℝ}
    (h : IsAngleFunction B ang) {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) :
    ang a b c = ang c b a :=
  (h hab hcb).2.1

/-- Characterization of zero angle `ang a b c = 0` for `a ≠ b`, `c ≠ b`. -/
theorem IsAngleFunction.eq_zero_iff {V : Type*} {B : V → V → V → Prop} {ang : V → V → V → ℝ}
    (h : IsAngleFunction B ang) {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) :
    ang a b c = 0 ↔ a = c ∨ B b a c ∨ B b c a :=
  (h hab hcb).2.2.1

/-- Characterization of straight angle `ang a b c = Real.pi` for `a ≠ b`, `c ≠ b`. -/
theorem IsAngleFunction.eq_pi_iff {V : Type*} {B : V → V → V → Prop} {ang : V → V → V → ℝ}
    (h : IsAngleFunction B ang) {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) :
    ang a b c = Real.pi ↔ B a b c :=
  (h hab hcb).2.2.2.1

/-- Ray-extension invariance `ang a b c = ang a b d` whenever `B b c d`. -/
theorem IsAngleFunction.ray_eq_right {V : Type*} {B : V → V → V → Prop} {ang : V → V → V → ℝ}
    (h : IsAngleFunction B ang) {a b c d : V} (hab : a ≠ b) (hcb : c ≠ b) (hbcd : B b c d) :
    ang a b c = ang a b d :=
  (h hab hcb).2.2.2.2 d hbcd

/-- Strict positivity of `Real.sin (ang a b c)` on any non-collinear triple of pairwise distinct
points. -/
theorem IsAngleFunction.sin_pos_of_not_collinear {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {ang : V → V → V → ℝ} (h : IsAngleFunction B ang)
    {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) (hncol : ¬ CollinearBetween B a b c) :
    0 < Real.sin (ang a b c) := by
  have h0 : ang a b c ≠ 0 := by
    intro heq
    rcases (h.eq_zero_iff hab hcb).mp heq with rfl | hbac | hbca
    · exact hac rfl
    · exact hncol (Or.inl hbac)
    · exact hncol (Or.inr (Or.inr (IsPseudometricBetweenness.symm hbca)))
  have hpi : ang a b c ≠ Real.pi := by
    intro heq
    exact hncol (Or.inr (Or.inl ((h.eq_pi_iff hab hcb).mp heq)))
  exact Real.sin_pos_of_pos_of_lt_pi
    (lt_of_le_of_ne (h.nonneg hab hcb) h0.symm)
    (lt_of_le_of_ne (h.le_pi hab hcb) hpi)

/-- **Menger's First Collinearity Theorem**: for three pairwise distinct points `a, b, c`,
collinearity `CollinearBetween B a b c` holds if and only if `ang a b c = 0 ∨ ang a b c = π`. -/
theorem IsAngleFunction.first_collinearity {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {ang : V → V → V → ℝ} (h : IsAngleFunction B ang)
    {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) :
    CollinearBetween B a b c ↔ ang a b c = 0 ∨ ang a b c = Real.pi := by
  constructor
  · rintro (hbac | habc | hacb)
    · exact Or.inl ((h.eq_zero_iff hab hcb).mpr (Or.inr (Or.inl hbac)))
    · exact Or.inr ((h.eq_pi_iff hab hcb).mpr habc)
    · exact Or.inl ((h.eq_zero_iff hab hcb).mpr
        (Or.inr (Or.inr (IsPseudometricBetweenness.symm hacb))))
  · rintro (h0 | hpi)
    · rcases (h.eq_zero_iff hab hcb).mp h0 with rfl | hbac | hbca
      · exact absurd rfl hac
      · exact Or.inl hbac
      · exact Or.inr (Or.inr (IsPseudometricBetweenness.symm hbca))
    · exact Or.inr (Or.inl ((h.eq_pi_iff hab hcb).mp hpi))

/-- An *angle space* (Menger 1931) on `V`: a strong betweenness relation `between` paired with a
compatible angle function `angle`. -/
@[ext]
structure AngleSpace (V : Type*) where
  /-- The underlying ternary betweenness relation. -/
  between : V → V → V → Prop
  /-- The unoriented angle measure `angle a b c` at vertex `b` between `a` and `c`. -/
  angle : V → V → V → ℝ
  /-- Strong betweenness axioms for `between`. -/
  isStrongBetweenness : IsStrongBetweenness between
  /-- Compatibility axioms between `between` and `angle`. -/
  isAngleFunction : IsAngleFunction between angle

attribute [instance] AngleSpace.isStrongBetweenness

/-- Collinearity of three points `a, b, c` in an angle space `S`. -/
def AngleSpace.Collinear {V : Type*} (S : AngleSpace V) (a b c : V) : Prop :=
  CollinearBetween S.between a b c

/-- Unfolding characterization of `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.collinear_def {V : Type*} (S : AngleSpace V) (a b c : V) :
    S.Collinear a b c ↔ CollinearBetween S.between a b c := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.Collinear`. -/
@[simp, grind =]
theorem AngleSpace.collinear_iff {V : Type*} {S : AngleSpace V} {a b c : V} :
    S.Collinear a b c ↔ S.between b a c ∨ S.between a b c ∨ S.between a c b := Iff.rfl

/-- Swapping the first two arguments preserves `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.Collinear.symm_left {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : S.Collinear b a c :=
  CollinearBetween.symm_left h

/-- Swapping the last two arguments preserves `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.Collinear.symm_right {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : S.Collinear a c b :=
  CollinearBetween.symm_right h

/-- Transposition `(1 3 2)` of `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.Collinear.perm_132 {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : S.Collinear a c b :=
  h.symm_right

/-- Transposition `(2 1 3)` of `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.Collinear.perm_213 {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : S.Collinear b a c :=
  h.symm_left

/-- Cyclic permutation `(2 3 1)` of `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.Collinear.perm_231 {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : S.Collinear b c a :=
  h.symm_left.symm_right

/-- Cyclic permutation `(3 1 2)` of `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.Collinear.perm_312 {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : S.Collinear c a b :=
  h.symm_right.symm_left

/-- Reversal `(3 2 1)` of `Metric.AngleSpace.Collinear`. -/
theorem AngleSpace.Collinear.perm_321 {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : S.Collinear c b a :=
  h.symm_left.symm_right.symm_left

/-- Any three collinear points in an angle space are pairwise distinct. -/
theorem AngleSpace.Collinear.pairwise_ne {V : Type*} {S : AngleSpace V} {a b c : V}
    (h : S.Collinear a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  CollinearBetween.pairwise_ne h

/-- An angle space `S` is *trivial* (degenerate/linear) if every triple of pairwise distinct
points is collinear. -/
def AngleSpace.IsTrivial {V : Type*} (S : AngleSpace V) : Prop :=
  ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → S.Collinear a b c

/-- Unfolding characterization of `Metric.AngleSpace.IsTrivial`. -/
theorem AngleSpace.isTrivial_def {V : Type*} (S : AngleSpace V) :
    S.IsTrivial ↔ ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → S.Collinear a b c := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsTrivial`. -/
@[simp, grind =]
theorem AngleSpace.isTrivial_iff {V : Type*} {S : AngleSpace V} :
    S.IsTrivial ↔
      ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
        S.between b a c ∨ S.between a b c ∨ S.between a c b := Iff.rfl

/-- An angle space `S` is *non-trivial* if there exists a non-collinear triple of pairwise
distinct points. -/
def AngleSpace.IsNonTrivial {V : Type*} (S : AngleSpace V) : Prop :=
  ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ S.Collinear a b c

/-- Unfolding characterization of `Metric.AngleSpace.IsNonTrivial`. -/
theorem AngleSpace.isNonTrivial_def {V : Type*} (S : AngleSpace V) :
    S.IsNonTrivial ↔ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ S.Collinear a b c := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsNonTrivial`. -/
@[simp, grind =]
theorem AngleSpace.isNonTrivial_iff {V : Type*} {S : AngleSpace V} :
    S.IsNonTrivial ↔
      ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        ¬ (S.between b a c ∨ S.between a b c ∨ S.between a c b) := Iff.rfl

/-- `S` is non-trivial if and only if `S` is not trivial. -/
theorem AngleSpace.isNonTrivial_iff_not_isTrivial {V : Type*} (S : AngleSpace V) :
    S.IsNonTrivial ↔ ¬ S.IsTrivial := by
  simp only [isNonTrivial_iff, isTrivial_iff, not_forall, exists_prop]

/-- An `n`-tuple `x : Fin n → V` is a *non-degenerate polygon* in `S` if its vertices are
pairwise distinct and no three distinct vertices are collinear in `S`. -/
def AngleSpace.IsNonDegeneratePolygon {V : Type*} (S : AngleSpace V) {n : ℕ}
    (x : Fin n → V) : Prop :=
  Function.Injective x ∧
    ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ¬ S.Collinear (x i) (x j) (x k)

/-- Unfolding characterization of `Metric.AngleSpace.IsNonDegeneratePolygon`. -/
theorem AngleSpace.isNonDegeneratePolygon_def {V : Type*} (S : AngleSpace V) {n : ℕ}
    (x : Fin n → V) :
    S.IsNonDegeneratePolygon x ↔
      Function.Injective x ∧
        ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ¬ S.Collinear (x i) (x j) (x k) := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsNonDegeneratePolygon`. -/
@[simp, grind =]
theorem AngleSpace.isNonDegeneratePolygon_iff {V : Type*} {S : AngleSpace V} {n : ℕ}
    {x : Fin n → V} :
    S.IsNonDegeneratePolygon x ↔
      Function.Injective x ∧
        ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
          ¬ (S.between (x j) (x i) (x k) ∨ S.between (x i) (x j) (x k) ∨
            S.between (x i) (x k) (x j)) := Iff.rfl

/-- An angle space `S` is *Euclidean* if the interior angles of every nondegenerate triangle sum
to `π`. -/
def AngleSpace.IsEuclidean {V : Type*} (S : AngleSpace V) : Prop :=
  ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → S.angle a b c + S.angle b c a + S.angle c a b = Real.pi

/-- Unfolding characterization of `Metric.AngleSpace.IsEuclidean`. -/
theorem AngleSpace.isEuclidean_def {V : Type*} (S : AngleSpace V) :
    S.IsEuclidean ↔
      ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
        S.angle a b c + S.angle b c a + S.angle c a b = Real.pi := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsEuclidean`. -/
@[simp, grind =]
theorem AngleSpace.isEuclidean_iff {V : Type*} {S : AngleSpace V} :
    S.IsEuclidean ↔
      ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c →
        S.angle a b c + S.angle b c a + S.angle c a b = Real.pi := Iff.rfl

/-- A distance function `d : V → V → ℝ` is *Euclidean-compatible* with `S` if the Euclidean law
of cosines holds for every nondegenerate hinge `(b, a, c)`. -/
def AngleSpace.IsEuclideanCompatibleDist {V : Type*} (S : AngleSpace V) (d : V → V → ℝ) : Prop :=
  ∀ ⦃b a c : V⦄, b ≠ a → c ≠ a →
    d b c ^ 2 = d a b ^ 2 + d a c ^ 2 - 2 * d a b * d a c * Real.cos (S.angle b a c)

/-- Unfolding characterization of `Metric.AngleSpace.IsEuclideanCompatibleDist`. -/
theorem AngleSpace.isEuclideanCompatibleDist_def {V : Type*} (S : AngleSpace V)
    (d : V → V → ℝ) :
    S.IsEuclideanCompatibleDist d ↔
      ∀ ⦃b a c : V⦄, b ≠ a → c ≠ a →
        d b c ^ 2 = d a b ^ 2 + d a c ^ 2 - 2 * d a b * d a c * Real.cos (S.angle b a c) :=
  Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsEuclideanCompatibleDist`. -/
@[simp, grind =]
theorem AngleSpace.isEuclideanCompatibleDist_iff {V : Type*} {S : AngleSpace V}
    {d : V → V → ℝ} :
    S.IsEuclideanCompatibleDist d ↔
      ∀ ⦃b a c : V⦄, b ≠ a → c ≠ a →
        d b c ^ 2 = d a b ^ 2 + d a c ^ 2 - 2 * d a b * d a c * Real.cos (S.angle b a c) :=
  Iff.rfl

/-- A metric space structure `m : MetricSpace V` is *Euclidean-compatible* with `S` if its
distance function satisfies `Metric.AngleSpace.IsEuclideanCompatibleDist`. -/
def AngleSpace.IsEuclideanCompatibleMetric {V : Type*} (S : AngleSpace V)
    (m : MetricSpace V) : Prop :=
  S.IsEuclideanCompatibleDist (@dist V m.toDist)

/-- Unfolding characterization of `Metric.AngleSpace.IsEuclideanCompatibleMetric`. -/
theorem AngleSpace.isEuclideanCompatibleMetric_def {V : Type*} (S : AngleSpace V)
    (m : MetricSpace V) :
    S.IsEuclideanCompatibleMetric m ↔ S.IsEuclideanCompatibleDist (@dist V m.toDist) := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsEuclideanCompatibleMetric`. -/
@[simp, grind =]
theorem AngleSpace.isEuclideanCompatibleMetric_iff {V : Type*} {S : AngleSpace V}
    {m : MetricSpace V} :
    S.IsEuclideanCompatibleMetric m ↔
      ∀ ⦃b a c : V⦄, b ≠ a → c ≠ a →
        @dist V m.toDist b c ^ 2 =
          @dist V m.toDist a b ^ 2 + @dist V m.toDist a c ^ 2 -
            2 * @dist V m.toDist a b * @dist V m.toDist a c * Real.cos (S.angle b a c) := Iff.rfl

/-- A *conformal map* (angle-preserving isomorphism) between angle spaces `S₁` and `S₂` is a
bijection preserving betweenness and all nondegenerate angles. -/
def AngleSpace.IsConformalMap {V W : Type*} (S₁ : AngleSpace V) (S₂ : AngleSpace W)
    (f : V → W) : Prop :=
  Function.Bijective f ∧
    (∀ a b c : V, S₁.between a b c ↔ S₂.between (f a) (f b) (f c)) ∧
    (∀ a b c : V, a ≠ b → c ≠ b → S₂.angle (f a) (f b) (f c) = S₁.angle a b c)

/-- Unfolding characterization of `Metric.AngleSpace.IsConformalMap`. -/
theorem AngleSpace.isConformalMap_def {V W : Type*} (S₁ : AngleSpace V) (S₂ : AngleSpace W)
    (f : V → W) :
    S₁.IsConformalMap S₂ f ↔
      Function.Bijective f ∧
        (∀ a b c : V, S₁.between a b c ↔ S₂.between (f a) (f b) (f c)) ∧
        (∀ a b c : V, a ≠ b → c ≠ b → S₂.angle (f a) (f b) (f c) = S₁.angle a b c) := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsConformalMap`. -/
@[simp, grind =]
theorem AngleSpace.isConformalMap_iff {V W : Type*} {S₁ : AngleSpace V} {S₂ : AngleSpace W}
    {f : V → W} :
    S₁.IsConformalMap S₂ f ↔
      Function.Bijective f ∧
        (∀ a b c : V, S₁.between a b c ↔ S₂.between (f a) (f b) (f c)) ∧
        (∀ a b c : V, a ≠ b → c ≠ b → S₂.angle (f a) (f b) (f c) = S₁.angle a b c) := Iff.rfl

/-- A *conformal embedding* between angle spaces `S₁` and `S₂` is an injection preserving
betweenness and all nondegenerate angles. -/
def AngleSpace.IsConformalEmbedding {V W : Type*} (S₁ : AngleSpace V) (S₂ : AngleSpace W)
    (f : V → W) : Prop :=
  Function.Injective f ∧
    (∀ a b c : V, S₁.between a b c ↔ S₂.between (f a) (f b) (f c)) ∧
    (∀ a b c : V, a ≠ b → c ≠ b → S₂.angle (f a) (f b) (f c) = S₁.angle a b c)

/-- Unfolding characterization of `Metric.AngleSpace.IsConformalEmbedding`. -/
theorem AngleSpace.isConformalEmbedding_def {V W : Type*} (S₁ : AngleSpace V) (S₂ : AngleSpace W)
    (f : V → W) :
    S₁.IsConformalEmbedding S₂ f ↔
      Function.Injective f ∧
        (∀ a b c : V, S₁.between a b c ↔ S₂.between (f a) (f b) (f c)) ∧
        (∀ a b c : V, a ≠ b → c ≠ b → S₂.angle (f a) (f b) (f c) = S₁.angle a b c) := Iff.rfl

/-- Simplification equivalence for `Metric.AngleSpace.IsConformalEmbedding`. -/
@[simp, grind =]
theorem AngleSpace.isConformalEmbedding_iff {V W : Type*} {S₁ : AngleSpace V}
    {S₂ : AngleSpace W} {f : V → W} :
    S₁.IsConformalEmbedding S₂ f ↔
      Function.Injective f ∧
        (∀ a b c : V, S₁.between a b c ↔ S₂.between (f a) (f b) (f c)) ∧
        (∀ a b c : V, a ≠ b → c ≠ b → S₂.angle (f a) (f b) (f c) = S₁.angle a b c) := Iff.rfl

/-- Every conformal map is a conformal embedding. -/
theorem AngleSpace.IsConformalMap.isConformalEmbedding {V W : Type*} {S₁ : AngleSpace V}
    {S₂ : AngleSpace W} {f : V → W} (hf : S₁.IsConformalMap S₂ f) :
    S₁.IsConformalEmbedding S₂ f :=
  ⟨hf.1.1, hf.2.1, hf.2.2⟩

/-- The identity map is a conformal embedding. -/
theorem AngleSpace.IsConformalEmbedding.refl {V : Type*} (S : AngleSpace V) :
    S.IsConformalEmbedding S id :=
  ⟨Function.injective_id, fun _ _ _ ↦ Iff.rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Composition of conformal embeddings is a conformal embedding. -/
theorem AngleSpace.IsConformalEmbedding.comp {U V W : Type*} {S₁ : AngleSpace U}
    {S₂ : AngleSpace V} {S₃ : AngleSpace W} {f : U → V} {g : V → W}
    (hg : S₂.IsConformalEmbedding S₃ g) (hf : S₁.IsConformalEmbedding S₂ f) :
    S₁.IsConformalEmbedding S₃ (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun a b c ↦ (hf.2.1 a b c).trans (hg.2.1 (f a) (f b) (f c)),
    fun a b c hab hcb ↦ (hg.2.2 (f a) (f b) (f c) (hf.1.ne hab) (hf.1.ne hcb)).trans
      (hf.2.2 a b c hab hcb)⟩

/-- Conformal maps preserve non-degenerate polygons. -/
theorem AngleSpace.IsConformalMap.isNonDegeneratePolygon {V W : Type*} {S₁ : AngleSpace V}
    {S₂ : AngleSpace W} {f : V → W} (hf : S₁.IsConformalMap S₂ f) {n : ℕ} {x : Fin n → V}
    (hx : S₁.IsNonDegeneratePolygon x) :
    S₂.IsNonDegeneratePolygon (f ∘ x) := by
  refine ⟨hf.1.1.comp hx.1, fun i j k hij hjk hik hcol ↦ hx.2 i j k hij hjk hik ?_⟩
  simp only [collinear_iff] at hcol ⊢
  rcases hcol with h | h | h
  · exact Or.inl ((hf.2.1 _ _ _).mpr h)
  · exact Or.inr (Or.inl ((hf.2.1 _ _ _).mpr h))
  · exact Or.inr (Or.inr ((hf.2.1 _ _ _).mpr h))

/-- Pullback of an angle space `S : AngleSpace W` along an injective map `ι : V → W`. -/
def AngleSpace.pullback {V W : Type*} (S : AngleSpace W) (ι : V → W)
    (hι : Function.Injective ι) : AngleSpace V where
  between a b c := S.between (ι a) (ι b) (ι c)
  angle a b c := S.angle (ι a) (ι b) (ι c)
  isStrongBetweenness :=
    { ne_of_rel := fun h ↦ by
        obtain ⟨h1, h2, h3⟩ := S.isStrongBetweenness.ne_of_rel h
        exact ⟨fun e ↦ h1 (congrArg ι e), fun e ↦ h2 (congrArg ι e),
          fun e ↦ h3 (congrArg ι e)⟩
      symm := fun h ↦ S.isStrongBetweenness.symm h
      not_swap_left := fun h ↦ S.isStrongBetweenness.not_swap_left h
      menger := fun h1 h2 ↦ S.isStrongBetweenness.menger h1 h2
      inner_trans := fun h1 h2 ↦ S.isStrongBetweenness.inner_trans h1 h2
      strong_trans := fun {p₁ p₂ p₃ q₁ q₂ q₃} hp hq u v huv huP huQ hvP hvQ
          x y z hxy hyz hxz hx hy hz ↦ by
        have map3 : ∀ {a : V} {r₁ r₂ r₃ : V},
            a ∈ ({r₁, r₂, r₃} : Set V) → ι a ∈ ({ι r₁, ι r₂, ι r₃} : Set W) := by
          intro a r₁ r₂ r₃ ha
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
          rcases ha with rfl | rfl | rfl <;> simp
        have map6 : ∀ {a : V},
            a ∈ ({p₁, p₂, p₃, q₁, q₂, q₃} : Set V) →
              ι a ∈ ({ι p₁, ι p₂, ι p₃, ι q₁, ι q₂, ι q₃} : Set W) := by
          intro a ha
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        exact S.isStrongBetweenness.strong_trans hp hq (ι u) (ι v) (hι.ne huv)
          (map3 huP) (map3 huQ) (map3 hvP) (map3 hvQ) (ι x) (ι y) (ι z)
          (hι.ne hxy) (hι.ne hyz) (hι.ne hxz) (map6 hx) (map6 hy) (map6 hz) }
  isAngleFunction := fun a b c hab hcb ↦ by
    refine ⟨⟨S.isAngleFunction.nonneg (hι.ne hab) (hι.ne hcb),
        S.isAngleFunction.le_pi (hι.ne hab) (hι.ne hcb)⟩,
      S.isAngleFunction.comm (hι.ne hab) (hι.ne hcb), ?_,
      S.isAngleFunction.eq_pi_iff (hι.ne hab) (hι.ne hcb),
      fun d hbcd ↦ S.isAngleFunction.ray_eq_right (hι.ne hab) (hι.ne hcb) hbcd⟩
    rw [S.isAngleFunction.eq_zero_iff (hι.ne hab) (hι.ne hcb), hι.eq_iff]

/-- Betweenness equivalence for `Metric.AngleSpace.pullback`. -/
@[simp, grind =]
theorem AngleSpace.pullback_between {V W : Type*} (S : AngleSpace W) (ι : V → W)
    (hι : Function.Injective ι) (a b c : V) :
    (S.pullback ι hι).between a b c ↔ S.between (ι a) (ι b) (ι c) := Iff.rfl

/-- Angle evaluation formula for `Metric.AngleSpace.pullback`. -/
@[simp, grind =]
theorem AngleSpace.pullback_angle {V W : Type*} (S : AngleSpace W) (ι : V → W)
    (hι : Function.Injective ι) (a b c : V) :
    (S.pullback ι hι).angle a b c = S.angle (ι a) (ι b) (ι c) := by
  unfold AngleSpace.pullback; rfl

/-- Collinearity equivalence for `Metric.AngleSpace.pullback`. -/
theorem AngleSpace.pullback_collinear_iff {V W : Type*} {S : AngleSpace W} {ι : V → W}
    (hι : Function.Injective ι) {a b c : V} :
    (S.pullback ι hι).Collinear a b c ↔ S.Collinear (ι a) (ι b) (ι c) := Iff.rfl

/-- An injective map `ι : V → W` is a conformal embedding from `S.pullback ι hι` to `S`. -/
theorem AngleSpace.isConformalEmbedding_pullback {V W : Type*} (S : AngleSpace W) (ι : V → W)
    (hι : Function.Injective ι) :
    (S.pullback ι hι).IsConformalEmbedding S ι :=
  ⟨hι, fun _ _ _ ↦ Iff.rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Pulling back a Euclidean angle space along an injection yields a Euclidean angle space. -/
theorem AngleSpace.isEuclidean_pullback {V W : Type*} {S : AngleSpace W}
    (heuc : S.IsEuclidean) (ι : V → W) (hι : Function.Injective ι) :
    (S.pullback ι hι).IsEuclidean :=
  fun _ _ _ hab hbc hac ↦ heuc _ _ _ (hι.ne hab) (hι.ne hbc) (hι.ne hac)

/-- Pulling back a Euclidean-compatible metric along an injection yields a Euclidean-compatible
metric on the pullback angle space. -/
theorem AngleSpace.isEuclideanCompatibleMetric_pullback {V W : Type*} {S : AngleSpace W}
    {m : MetricSpace W} (hm : S.IsEuclideanCompatibleMetric m) (ι : V → W)
    (hι : Function.Injective ι) :
    (S.pullback ι hι).IsEuclideanCompatibleMetric (@MetricSpace.induced V W ι hι m) :=
  fun _ _ _ hba hca ↦ hm (hι.ne hba) (hι.ne hca)

/-- Induced angle space on a subset `s : Set W` of an angle space `S : AngleSpace W`. -/
def AngleSpace.subtype {W : Type*} (S : AngleSpace W) (s : Set W) : AngleSpace s :=
  S.pullback Subtype.val Subtype.coe_injective

/-- Betweenness equivalence for `Metric.AngleSpace.subtype`. -/
@[simp, grind =]
theorem AngleSpace.subtype_between {W : Type*} (S : AngleSpace W) (s : Set W) (a b c : s) :
    (S.subtype s).between a b c ↔ S.between a.val b.val c.val := Iff.rfl

/-- Angle evaluation formula for `Metric.AngleSpace.subtype`. -/
@[simp, grind =]
theorem AngleSpace.subtype_angle {W : Type*} (S : AngleSpace W) (s : Set W) (a b c : s) :
    (S.subtype s).angle a b c = S.angle a.val b.val c.val := by
  unfold AngleSpace.subtype; simp

end AngleSpaces

/-! ### Metric, Inner-Product, and Unit-Circle Realizations -/

section Realizations

private lemma isAngleFunction_comparisonAngle_of_ray_eq {X : Type*} [MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d) :
    IsAngleFunction (StrictBetween (V := X)) (fun a b c ↦ comparisonAngle b a c) := by
  intro a b c hab hcb
  refine ⟨⟨comparisonAngle_nonneg b a c, comparisonAngle_le_pi b a c⟩,
    comparisonAngle_comm b a c, ?_, ?_, fun d hbcd ↦ hcol a b c d hab hbcd⟩
  · rw [comparisonAngle_eq_zero_iff hab hcb]
    constructor
    · intro hd
      by_cases hac : a = c
      · exact Or.inl hac
      · rcases le_or_gt (dist b a) (dist b c) with hle | hgt
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd
          exact Or.inr (Or.inl ⟨hab.symm, hac, hcb.symm, by linarith⟩)
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hd
          refine Or.inr (Or.inr ⟨hcb.symm, Ne.symm hac, hab.symm, ?_⟩)
          rw [dist_comm c a]; linarith
    · rintro (rfl | hbac | hbca)
      · simp [dist_self]
      · have hd : dist b a + dist a c = dist b c := hbac.2.2.2
        have hsub : dist b a - dist b c = -dist a c := by linarith
        rw [hsub, abs_of_nonpos (by linarith [dist_nonneg (x := a) (y := c)]), neg_neg]
      · have hd : dist b c + dist c a = dist b a := hbca.2.2.2
        have hsub : dist b a - dist b c = dist a c := by rw [dist_comm a c]; linarith
        rw [hsub, abs_of_nonneg dist_nonneg]
  · rw [comparisonAngle_eq_pi_iff hab hcb]
    refine ⟨fun hd ↦ ⟨hab, hcb.symm, ?_, hd.symm⟩, fun habc ↦ habc.2.2.2.symm⟩
    intro hac
    subst hac
    have hpos : 0 < dist a b := dist_pos.mpr hab
    rw [dist_self, dist_comm b a] at hd
    linarith

/-- Canonical angle space on a metric space `(X, d)` whose Euclidean comparison angles are
invariant along strict-betweenness rays. -/
noncomputable def AngleSpace.ofMetricSpace {X : Type*} [MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d) :
    AngleSpace X where
  between := StrictBetween
  angle a b c := comparisonAngle b a c
  isStrongBetweenness := isStrongBetweenness_strictBetween_of_comparisonAngle_eq hcol
  isAngleFunction := isAngleFunction_comparisonAngle_of_ray_eq hcol

/-- Betweenness projection for `Metric.AngleSpace.ofMetricSpace`. -/
@[simp]
theorem AngleSpace.ofMetricSpace_between {X : Type*} [MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d) :
    (AngleSpace.ofMetricSpace hcol).between = StrictBetween := by
  unfold AngleSpace.ofMetricSpace; rfl

/-- Angle projection for `Metric.AngleSpace.ofMetricSpace`. -/
@[simp]
theorem AngleSpace.ofMetricSpace_angle {X : Type*} [MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d) (a b c : X) :
    (AngleSpace.ofMetricSpace hcol).angle a b c = comparisonAngle b a c := by
  unfold AngleSpace.ofMetricSpace; rfl

/-- The metric on `X` is Euclidean-compatible with `Metric.AngleSpace.ofMetricSpace hcol`. -/
theorem isEuclideanCompatibleMetric_ofMetricSpace {X : Type*} [m : MetricSpace X]
    (hcol : ∀ a b c d : X, a ≠ b → StrictBetween b c d →
      comparisonAngle b a c = comparisonAngle b a d) :
    (AngleSpace.ofMetricSpace hcol).IsEuclideanCompatibleMetric m :=
  fun _ _ _ _ _ ↦ dist_sq_eq_of_comparisonAngle _ _ _

/-- Canonical angle space on any real inner product space `E`, induced by `Metric.StrictBetween`
and `Metric.comparisonAngle` (which agrees with `InnerProductGeometry.angle`). -/
noncomputable def AngleSpace.ofInnerProductSpace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    AngleSpace E :=
  AngleSpace.ofMetricSpace innerProductSpace_comparisonAngle_ray_eq

/-- Betweenness projection for `Metric.AngleSpace.ofInnerProductSpace`. -/
@[simp]
theorem AngleSpace.ofInnerProductSpace_between (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (AngleSpace.ofInnerProductSpace E).between = StrictBetween := by
  unfold AngleSpace.ofInnerProductSpace; simp

/-- Angle projection for `Metric.AngleSpace.ofInnerProductSpace`. -/
@[simp]
theorem AngleSpace.ofInnerProductSpace_angle (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) :
    (AngleSpace.ofInnerProductSpace E).angle a b c = comparisonAngle b a c := by
  unfold AngleSpace.ofInnerProductSpace; simp

/-- Every real inner product space is Euclidean as an angle space (`α + β + γ = π`). -/
theorem isEuclidean_ofInnerProductSpace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (AngleSpace.ofInnerProductSpace E).IsEuclidean := by
  intro a b c hab hbc _
  simp only [AngleSpace.ofInnerProductSpace_angle, comparisonAngle_eq_innerProduct_angle]
  have htri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab.symm
  simpa [EuclideanGeometry.angle, vsub_eq_sub] using htri

/-- The canonical norm-induced metric on any real inner product space `E` is
Euclidean-compatible with `Metric.AngleSpace.ofInnerProductSpace E`. -/
theorem isEuclideanCompatibleMetric_ofInnerProductSpace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (AngleSpace.ofInnerProductSpace E).IsEuclideanCompatibleMetric inferInstance :=
  isEuclideanCompatibleMetric_ofMetricSpace innerProductSpace_comparisonAngle_ray_eq

private lemma not_strictBetween_unitSphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b c d : Metric.sphere (0 : E) 1) :
    ¬ StrictBetween b c d := by
  rintro ⟨hbc, hcd, hbd, hd⟩
  have hb1 : ‖b.val‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  have hc1 : ‖c.val‖ = 1 := mem_sphere_zero_iff_norm.mp c.property
  have hd1 : ‖d.val‖ = 1 := mem_sphere_zero_iff_norm.mp d.property
  have hbc' : b.val ≠ c.val := Subtype.coe_ne_coe.mpr hbc
  have hcd' : c.val ≠ d.val := Subtype.coe_ne_coe.mpr hcd
  have hbd' : b.val ≠ d.val := Subtype.coe_ne_coe.mpr hbd
  have hd' : dist b.val c.val + dist c.val d.val = dist b.val d.val := hd
  have hpi : comparisonAngle c.val b.val d.val = Real.pi :=
    (comparisonAngle_eq_pi_iff hbc' hcd'.symm).mpr hd'.symm
  rw [comparisonAngle_eq_innerProduct_angle, InnerProductGeometry.angle_eq_pi_iff] at hpi
  obtain ⟨_, r, hr, hrel⟩ := hpi
  have hlin : (1 - r) • c.val = d.val - r • b.val := by
    calc (1 - r) • c.val = 1 • c.val - r • c.val := sub_smul 1 r c.val
      _ = d.val - (d.val - c.val) - r • c.val := by rw [one_smul, sub_sub_cancel]
      _ = d.val - r • (b.val - c.val) - r • c.val := by rw [hrel]
      _ = d.val - r • b.val := by rw [smul_sub]; abel
  have hsq1 : ‖(1 - r) • c.val‖ ^ 2 = (1 - r) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc1, one_pow, mul_one]
  have hsq2 : ‖d.val - r • b.val‖ ^ 2 = 1 - 2 * r * ⟪d.val, b.val⟫ + r ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hd1, hb1]
    ring
  rw [hlin, hsq2] at hsq1
  have hinner : ⟪d.val, b.val⟫ = 1 := by
    have : 2 * r * (⟪d.val, b.val⟫ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2r | h1
    · linarith
    · linarith
  have hdiff_sq : ‖d.val - b.val‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hd1, hb1, hinner]
    ring
  have hdiff0 : d.val - b.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  exact hbd' (sub_eq_zero.mp hdiff0).symm

/-- Canonical angle space on the Euclidean unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, induced by the ambient Euclidean metric. -/
noncomputable def unitCircleAngleSpace :
    AngleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  AngleSpace.ofMetricSpace fun _ b c d _ hbcd ↦ absurd hbcd (not_strictBetween_unitSphere b c d)

private noncomputable def circlePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (![x, y] : Fin 2 → ℝ)

private lemma circlePoint_inner (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪circlePoint x₁ y₁, circlePoint x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [circlePoint, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma circlePoint_norm_sq (x y : ℝ) :
    ‖circlePoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, circlePoint_inner]
  ring

private lemma circlePoint_dist (x₁ y₁ x₂ y₂ : ℝ) :
    dist (circlePoint x₁ y₁) (circlePoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  have hsub : circlePoint x₁ y₁ - circlePoint x₂ y₂ = circlePoint (x₁ - x₂) (y₁ - y₂) := by
    ext i; fin_cases i <;> simp [circlePoint]
  rw [dist_eq_norm, hsub]
  refine ((Real.sqrt_eq_iff_mul_self_eq (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (norm_nonneg (circlePoint (x₁ - x₂) (y₁ - y₂)))).mpr ?_).symm
  rw [← sq, circlePoint_norm_sq]

/-- Base-case verification of Toeplitz's inscribed square theorem on `Metric.unitCircleAngleSpace`:
the four cardinal points `(1, 0)`, `(0, 1)`, `(-1, 0)`, `(0, -1)` form a non-degenerate tetragon
with right corner angles `π / 2` and diagonal angles `π / 4`. -/
theorem inscribedSquare_unitCircleAngleSpace :
    ∃ a b c d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      unitCircleAngleSpace.IsNonDegeneratePolygon (![a, b, c, d] : Fin 4 → _) ∧
      unitCircleAngleSpace.angle a b c = Real.pi / 2 ∧
      unitCircleAngleSpace.angle b c d = Real.pi / 2 ∧
      unitCircleAngleSpace.angle c d a = Real.pi / 2 ∧
      unitCircleAngleSpace.angle d a b = Real.pi / 2 ∧
      unitCircleAngleSpace.angle a c b = Real.pi / 4 ∧
      unitCircleAngleSpace.angle a c d = Real.pi / 4 ∧
      unitCircleAngleSpace.angle b d a = Real.pi / 4 ∧
      unitCircleAngleSpace.angle b d c = Real.pi / 4 ∧
      unitCircleAngleSpace.angle c a b = Real.pi / 4 ∧
      unitCircleAngleSpace.angle c a d = Real.pi / 4 ∧
      unitCircleAngleSpace.angle d b a = Real.pi / 4 ∧
      unitCircleAngleSpace.angle d b c = Real.pi / 4 := by
  have hmem : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      circlePoint x y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x y hxy
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖circlePoint x y‖ ^ 2 = 1 := by rw [circlePoint_norm_sq, hxy]
    nlinarith [norm_nonneg (circlePoint x y)]
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨circlePoint 1 0, hmem 1 0 (by norm_num)⟩
  let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨circlePoint 0 1, hmem 0 1 (by norm_num)⟩
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨circlePoint (-1) 0, hmem (-1) 0 (by norm_num)⟩
  let d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨circlePoint 0 (-1), hmem 0 (-1) (by norm_num)⟩
  have h_ab : dist a b = Real.sqrt 2 := by
    change dist (circlePoint 1 0) (circlePoint 0 1) = Real.sqrt 2
    rw [circlePoint_dist]; norm_num
  have h_bc : dist b c = Real.sqrt 2 := by
    change dist (circlePoint 0 1) (circlePoint (-1) 0) = Real.sqrt 2
    rw [circlePoint_dist]; norm_num
  have h_cd : dist c d = Real.sqrt 2 := by
    change dist (circlePoint (-1) 0) (circlePoint 0 (-1)) = Real.sqrt 2
    rw [circlePoint_dist]; norm_num
  have h_da : dist d a = Real.sqrt 2 := by
    change dist (circlePoint 0 (-1)) (circlePoint 1 0) = Real.sqrt 2
    rw [circlePoint_dist]; norm_num
  have h_ac : dist a c = 2 := by
    change dist (circlePoint 1 0) (circlePoint (-1) 0) = 2
    rw [circlePoint_dist]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h_bd : dist b d = 2 := by
    change dist (circlePoint 0 1) (circlePoint 0 (-1)) = 2
    rw [circlePoint_dist]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hab : a ≠ b := dist_pos.mp (by rw [h_ab]; positivity)
  have hac : a ≠ c := dist_pos.mp (by rw [h_ac]; positivity)
  have had : a ≠ d := dist_pos.mp (by rw [dist_comm, h_da]; positivity)
  have hbc : b ≠ c := dist_pos.mp (by rw [h_bc]; positivity)
  have hbd : b ≠ d := dist_pos.mp (by rw [h_bd]; positivity)
  have hcd : c ≠ d := dist_pos.mp (by rw [h_cd]; positivity)
  have hright : ∀ p q r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      dist q p = Real.sqrt 2 → dist q r = Real.sqrt 2 → dist p r = 2 →
      unitCircleAngleSpace.angle p q r = Real.pi / 2 := by
    intro p q r hqp hqr hpr
    change comparisonAngle q p r = Real.pi / 2
    rw [comparisonAngle_def, comparisonCos_def, hqp, hqr, hpr, Real.sq_sqrt zero_le_two]
    norm_num
  have hdiag : ∀ p q r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      dist q p = 2 → dist q r = Real.sqrt 2 → dist p r = Real.sqrt 2 →
      unitCircleAngleSpace.angle p q r = Real.pi / 4 := by
    intro p q r hqp hqr hpr
    change comparisonAngle q p r = Real.pi / 4
    rw [comparisonAngle_def, comparisonCos_def, hqp, hqr, hpr, Real.sq_sqrt zero_le_two]
    have hval : (2 ^ 2 + 2 - 2) / (2 * 2 * Real.sqrt 2) = Real.sqrt 2 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      linarith
    rw [hval, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_,
    hright a b c (by rw [dist_comm, h_ab]) h_bc h_ac,
    hright b c d (by rw [dist_comm, h_bc]) h_cd h_bd,
    hright c d a (by rw [dist_comm, h_cd]) h_da (by rw [dist_comm, h_ac]),
    hright d a b (by rw [dist_comm, h_da]) h_ab (by rw [dist_comm, h_bd]),
    hdiag a c b (by rw [dist_comm, h_ac]) (by rw [dist_comm, h_bc]) h_ab,
    hdiag a c d (by rw [dist_comm, h_ac]) h_cd (by rw [dist_comm, h_da]),
    hdiag b d a (by rw [dist_comm, h_bd]) h_da (by rw [dist_comm, h_ab]),
    hdiag b d c (by rw [dist_comm, h_bd]) (by rw [dist_comm, h_cd]) h_bc,
    hdiag c a b h_ac h_ab (by rw [dist_comm, h_bc]),
    hdiag c a d h_ac (by rw [dist_comm, h_da]) h_cd,
    hdiag d b a h_bd (by rw [dist_comm, h_ab]) h_da,
    hdiag d b c h_bd h_bc (by rw [dist_comm, h_cd])⟩
  refine ⟨?_, fun i j k hij hjk hik hcol ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd (hij : a = b) hab
      | exact absurd (hij : b = a) hab.symm
      | exact absurd (hij : a = c) hac
      | exact absurd (hij : c = a) hac.symm
      | exact absurd (hij : a = d) had
      | exact absurd (hij : d = a) had.symm
      | exact absurd (hij : b = c) hbc
      | exact absurd (hij : c = b) hbc.symm
      | exact absurd (hij : b = d) hbd
      | exact absurd (hij : d = b) hbd.symm
      | exact absurd (hij : c = d) hcd
      | exact absurd (hij : d = c) hcd.symm
  · simp only [AngleSpace.collinear_iff, unitCircleAngleSpace] at hcol
    rcases hcol with h | h | h <;> exact not_strictBetween_unitSphere _ _ _ h

/-- **Angle-Space Inscribed Square Conjecture** (Toeplitz's inscribed square problem in the
setting of Menger's angle spaces): every angle space `S : AngleSpace V` conformal to a planar
Jordan curve `γ : S¹ ↪ ℝ²` (`Topology.IsEmbedding γ`) contains four pairwise distinct points
`a, b, c, d` forming a non-degenerate tetragon whose four corner angles equal `π / 2` and whose
eight side-diagonal angles equal `π / 4`. -/
def InscribedSquareAngleConjecture.{u} : Prop :=
  ∀ {V : Type u} (S : AngleSpace V)
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Topology.IsEmbedding γ),
    (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → V,
      ((AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).pullback
        γ hγ.injective).IsConformalMap S f) →
      ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        S.IsNonDegeneratePolygon (![a, b, c, d] : Fin 4 → V) ∧
        S.angle a b c = Real.pi / 2 ∧
        S.angle b c d = Real.pi / 2 ∧
        S.angle c d a = Real.pi / 2 ∧
        S.angle d a b = Real.pi / 2 ∧
        S.angle a c b = Real.pi / 4 ∧
        S.angle a c d = Real.pi / 4 ∧
        S.angle b d a = Real.pi / 4 ∧
        S.angle b d c = Real.pi / 4 ∧
        S.angle c a b = Real.pi / 4 ∧
        S.angle c a d = Real.pi / 4 ∧
        S.angle d b a = Real.pi / 4 ∧
        S.angle d b c = Real.pi / 4

/-- Unfolding characterization of `Metric.InscribedSquareAngleConjecture`. -/
theorem inscribedSquareAngleConjecture_def.{u} :
    InscribedSquareAngleConjecture.{u} ↔
      ∀ {V : Type u} (S : AngleSpace V)
        (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
        (hγ : Topology.IsEmbedding γ),
        (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → V,
          ((AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).pullback
            γ hγ.injective).IsConformalMap S f) →
          ∃ a b c d : V,
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            S.IsNonDegeneratePolygon (![a, b, c, d] : Fin 4 → V) ∧
            S.angle a b c = Real.pi / 2 ∧
            S.angle b c d = Real.pi / 2 ∧
            S.angle c d a = Real.pi / 2 ∧
            S.angle d a b = Real.pi / 2 ∧
            S.angle a c b = Real.pi / 4 ∧
            S.angle a c d = Real.pi / 4 ∧
            S.angle b d a = Real.pi / 4 ∧
            S.angle b d c = Real.pi / 4 ∧
            S.angle c a b = Real.pi / 4 ∧
            S.angle c a d = Real.pi / 4 ∧
            S.angle d b a = Real.pi / 4 ∧
            S.angle d b c = Real.pi / 4 := Iff.rfl

end Realizations

end Metric

end
