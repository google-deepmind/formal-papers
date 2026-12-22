module

public import PaperLib.Topology.MetricSpace.QuasiMetric.UltraQuasiMetric
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Asymmetric Hausdorff Ultra-Quasi-Metrics and Joincompact Hyperspaces

This module develops directed point-to-set and set-to-point distances (`Metric.distPtSet`,
`Metric.distSetPt`), nonempty joincompact subsets (`Metric.IsJoinCompact`,
`Metric.IsJoinCompactValued`, `Metric.JoinCompacts`), the asymmetric Hausdorff
ultra-quasi-pseudometric (`Metric.quasiHausdorffDist`), and the join-biclosed class
$S_{\mathrm{cl}}$ (`Metric.IsJoinBiClosed`, `Metric.JoinBiClosedCompacts`) on which
`Metric.quasiHausdorffDist` restricts to a $T_0$-ultra-quasi-metric following Künzi and Ryser
(1995).

## Main declarations

- `Metric.distPtSet`, `Metric.distSetPt`: asymmetric distances $d(x, A) = \inf_{a \in A} d(x, a)$
  and $d(A, x) = \inf_{a \in A} d(a, x)$, with strong triangle inequalities and attainment on
  joincompact sets.
- `Metric.IsJoinCompact`, `Metric.IsJoinCompactValued`, `Metric.JoinCompacts`: nonempty sets
  compact in `Metric.Symmetrized d`, with `SetLike` API and `JoinCompacts.singleton`.
- `Metric.quasiHausdorffDist`: the Hausdorff ultra-quasi-pseudometric
  $H(A, B) = \max\bigl(\sup_{a \in A} d(a, B),\, \sup_{b \in B} d(A, b)\bigr)$, satisfying the
  strong triangle inequality and bounded above by `Metric.hausdorffDist` on symmetrizations.
- `Metric.IsJoinBiClosed`, `Metric.JoinBiClosedCompacts`: Künzi's class
  $S_{\mathrm{cl}} = \{A \subseteq X \mid A = \mathrm{cl}_{\tau(d)}(A) \cap
  \mathrm{cl}_{\tau(d^{-1})}(A)\}$, $T_0$-ultra-quasi-metric separation on
  `JoinBiClosedCompacts d`, and an explicit Bonsangue witness showing that
  `JoinCompacts bonsangueDist` itself fails $T_0$ separation.

## References

- H.-P. A. Künzi and C. Ryser, *The Bourbaki quasi-uniformity*, Topology Proc. 20 (1995),
  161–183.
* Collins Amburo Agyingi, Yaé Ulrich Gaba, *Common Coupled Fixed Point Theorems for Maps in a
  $T_0$-ultra-quasi-metric Space*, arXiv:1412.1362 (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Set
open scoped NNReal Topology

universe u

open Metric

namespace PaperLib.Metric

/-! ### Directed Point-Set Distances -/

section PointSetDistances

variable {X : Type*}

/-- Forward point-to-set distance $d(x, A) = \inf_{a \in A} d(x, a)$.
Callers should guard nonemptiness of $A$ and nonnegativity of $d$. -/
@[expose] noncomputable def distPtSet (d : X → X → ℝ) (x : X) (A : Set X) : ℝ :=
  sInf ((fun a ↦ d x a) '' A)

lemma distPtSet_def (d : X → X → ℝ) (x : X) (A : Set X) :
    distPtSet d x A = sInf ((fun a ↦ d x a) '' A) := rfl

/-- Backward set-to-point distance $d(A, x) = \inf_{a \in A} d(a, x)$.
Callers should guard nonemptiness of $A$ and nonnegativity of $d$. -/
@[expose] noncomputable def distSetPt (d : X → X → ℝ) (A : Set X) (x : X) : ℝ :=
  sInf ((fun a ↦ d a x) '' A)

lemma distSetPt_def (d : X → X → ℝ) (A : Set X) (x : X) :
    distSetPt d A x = sInf ((fun a ↦ d a x) '' A) := rfl

@[simp, grind =]
lemma distPtSet_dualPremetric (d : X → X → ℝ) (x : X) (A : Set X) :
    distPtSet (QuasiUniformity.dualPremetric d) x A = distSetPt d A x := rfl

@[simp, grind =]
lemma distSetPt_dualPremetric (d : X → X → ℝ) (A : Set X) (x : X) :
    distSetPt (QuasiUniformity.dualPremetric d) A x = distPtSet d x A := rfl

@[simp, grind =]
lemma distPtSet_singleton (d : X → X → ℝ) (x y : X) :
    distPtSet d x {y} = d x y := by
  simp [distPtSet_def]

@[simp, grind =]
lemma distSetPt_singleton (d : X → X → ℝ) (x y : X) :
    distSetPt d {x} y = d x y := by
  simp [distSetPt_def]

lemma distPtSet_nonneg {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    (x : X) (A : Set X) : 0 ≤ distPtSet d x A :=
  Real.sInf_nonneg fun _ ⟨a, _, ha⟩ ↦ ha ▸ hd.nonneg x a

lemma distSetPt_nonneg {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    (A : Set X) (x : X) : 0 ≤ distSetPt d A x :=
  Real.sInf_nonneg fun _ ⟨a, _, ha⟩ ↦ ha ▸ hd.nonneg a x

lemma distPtSet_le_of_mem {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    {x a : X} {A : Set X} (ha : a ∈ A) : distPtSet d x A ≤ d x a :=
  csInf_le ⟨0, fun _ ⟨b, _, hb⟩ ↦ hb ▸ hd.nonneg x b⟩ ⟨a, ha, rfl⟩

lemma distSetPt_le_of_mem {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    {x a : X} {A : Set X} (ha : a ∈ A) : distSetPt d A x ≤ d a x :=
  csInf_le ⟨0, fun _ ⟨b, _, hb⟩ ↦ hb ▸ hd.nonneg b x⟩ ⟨a, ha, rfl⟩

lemma distPtSet_eq_zero_of_mem {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    {x : X} {A : Set X} (hx : x ∈ A) : distPtSet d x A = 0 :=
  le_antisymm ((distPtSet_le_of_mem hd hx).trans_eq (hd.self x)) (distPtSet_nonneg hd x A)

lemma distSetPt_eq_zero_of_mem {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    {x : X} {A : Set X} (hx : x ∈ A) : distSetPt d A x = 0 :=
  le_antisymm ((distSetPt_le_of_mem hd hx).trans_eq (hd.self x)) (distSetPt_nonneg hd A x)

lemma le_distPtSet_iff {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    {x : X} {A : Set X} (hA : A.Nonempty) {r : ℝ} :
    r ≤ distPtSet d x A ↔ ∀ a ∈ A, r ≤ d x a := by
  refine ⟨fun h a ha ↦ h.trans (distPtSet_le_of_mem hd ha), fun h ↦ ?_⟩
  refine le_csInf (hA.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

lemma le_distSetPt_iff {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    {x : X} {A : Set X} (hA : A.Nonempty) {r : ℝ} :
    r ≤ distSetPt d A x ↔ ∀ a ∈ A, r ≤ d a x :=
  le_distPtSet_iff (QuasiUniformity.isPremetric_dualPremetric_iff.mpr hd) hA

lemma exists_lt_of_distPtSet_lt {d : X → X → ℝ} {x : X} {A : Set X} (hA : A.Nonempty)
    {r : ℝ} (hr : distPtSet d x A < r) : ∃ a ∈ A, d x a < r := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hA.image (d x ·)) hr
  exact ⟨a, ha, hlt⟩

lemma exists_lt_of_distSetPt_lt {d : X → X → ℝ} {x : X} {A : Set X} (hA : A.Nonempty)
    {r : ℝ} (hr : distSetPt d A x < r) : ∃ a ∈ A, d a x < r :=
  exists_lt_of_distPtSet_lt (d := QuasiUniformity.dualPremetric d) hA hr

/-- Strong triangle inequality for point-to-set distance:
$d(x, B) \le \max(d(x, y), d(y, B))$. -/
theorem distPtSet_triangle_max {d : X → X → ℝ} (hd : IsUltraQuasiPseudometric d)
    (x y : X) {B : Set X} (hB : B.Nonempty) :
    distPtSet d x B ≤ max (d x y) (distPtSet d y B) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨b, hb, hdb⟩ := exists_lt_of_distPtSet_lt hB (lt_add_of_pos_right (distPtSet d y B) hε)
  calc distPtSet d x B
    _ ≤ d x b := distPtSet_le_of_mem hd.isPremetric hb
    _ ≤ max (d x y) (d y b) := hd.triangle_max x y b
    _ ≤ max (d x y) (distPtSet d y B + ε) := max_le_max_left _ hdb.le
    _ ≤ max (d x y) (distPtSet d y B) + ε :=
        max_le (le_add_of_le_of_nonneg (le_max_left _ _) hε.le)
          (add_le_add (le_max_right _ _) le_rfl)

/-- Strong triangle inequality for set-to-point distance:
$d(B, x) \le \max(d(B, y), d(y, x))$. -/
theorem distSetPt_triangle_max {d : X → X → ℝ} (hd : IsUltraQuasiPseudometric d)
    {B : Set X} (hB : B.Nonempty) (y x : X) :
    distSetPt d B x ≤ max (distSetPt d B y) (d y x) := by
  rw [max_comm]
  simpa only [distPtSet_dualPremetric, QuasiUniformity.dualPremetric_apply] using
    distPtSet_triangle_max hd.dualPremetric x y hB

end PointSetDistances

/-! ### Joincompact Sets and Distance Attainment -/

section JoinCompact

variable {X : Type*}

/-- A subset $A \subseteq X$ of a $T_0$-quasi-metric space is *nonempty joincompact* if $A$ is
nonempty and compact in the symmetrized metric space `Metric.Symmetrized d`. -/
@[expose] def IsJoinCompact (d : X → X → ℝ) [IsT0QuasiMetric d] (A : Set X) : Prop :=
  A.Nonempty ∧ IsCompact (toSymm d '' A)

lemma isJoinCompact_def (d : X → X → ℝ) [IsT0QuasiMetric d] (A : Set X) :
    IsJoinCompact d A = (A.Nonempty ∧ IsCompact (toSymm d '' A)) := rfl

@[simp, grind =]
lemma isJoinCompact_iff {d : X → X → ℝ} [IsT0QuasiMetric d] {A : Set X} :
    IsJoinCompact d A ↔ A.Nonempty ∧ IsCompact (toSymm d '' A) := Iff.rfl

lemma IsJoinCompact.nonempty {d : X → X → ℝ} [IsT0QuasiMetric d] {A : Set X}
    (hA : IsJoinCompact d A) : A.Nonempty := hA.1

lemma IsJoinCompact.isCompact {d : X → X → ℝ} [IsT0QuasiMetric d] {A : Set X}
    (hA : IsJoinCompact d A) : IsCompact (toSymm d '' A) := hA.2

lemma IsJoinCompact.isClosed {d : X → X → ℝ} [IsT0QuasiMetric d] {A : Set X}
    (hA : IsJoinCompact d A) : IsClosed (toSymm d '' A) := hA.2.isClosed

lemma IsJoinCompact.isBounded {d : X → X → ℝ} [IsT0QuasiMetric d] {A : Set X}
    (hA : IsJoinCompact d A) : Bornology.IsBounded (toSymm d '' A) := hA.2.isBounded

theorem isJoinCompact_singleton (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) :
    IsJoinCompact d ({x} : Set X) :=
  ⟨singleton_nonempty x, by simp⟩

/-- A multivalued map $T : Y \to \mathcal{P}(X)$ is *joincompact valued* if $T(y)$ is nonempty and
joincompact for every $y \in Y$. -/
@[expose] def IsJoinCompactValued {Y : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d]
    (T : Y → Set X) : Prop :=
  ∀ y, IsJoinCompact d (T y)

lemma isJoinCompactValued_def {Y : Type*} (d : X → X → ℝ) [IsT0QuasiMetric d] (T : Y → Set X) :
    IsJoinCompactValued d T = ∀ y, IsJoinCompact d (T y) := rfl

@[grind =]
lemma isJoinCompactValued_iff {Y : Type*} {d : X → X → ℝ} [IsT0QuasiMetric d] {T : Y → Set X} :
    IsJoinCompactValued d T ↔ ∀ y, IsJoinCompact d (T y) := Iff.rfl

/-- Every forward distance $a \mapsto d(x, a)$ is $1$-Lipschitz on `Metric.Symmetrized d`. -/
private lemma continuous_symm_dist_right (d : X → X → ℝ) [hd : IsT0QuasiMetric d] (x : X) :
    Continuous (fun p : Symmetrized d ↦ d x (ofSymm d p)) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {q} hq ↦ ?_⟩
  rw [Real.dist_eq]
  have h := abs_sub_le_symmetrizeDist_add hd.isQuasiPseudometric x (ofSymm d q) x (ofSymm d p)
  have hself : symmetrizeDist d x x = 0 := by simp [symmetrizeDist_apply, hd.isPremetric.self x]
  rw [hself, zero_add] at h
  exact h.trans_lt (by simpa [dist_symmetrized_def, symmetrizeDist_comm] using hq)

/-- Every backward distance $a \mapsto d(a, x)$ is $1$-Lipschitz on `Metric.Symmetrized d`. -/
private lemma continuous_symm_dist_left (d : X → X → ℝ) [hd : IsT0QuasiMetric d] (x : X) :
    Continuous (fun p : Symmetrized d ↦ d (ofSymm d p) x) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {q} hq ↦ ?_⟩
  rw [Real.dist_eq]
  have h := abs_sub_le_symmetrizeDist_add hd.isQuasiPseudometric (ofSymm d q) x (ofSymm d p) x
  have hself : symmetrizeDist d x x = 0 := by simp [symmetrizeDist_apply, hd.isPremetric.self x]
  rw [hself, add_zero] at h
  exact h.trans_lt (by simpa [dist_symmetrized_def, symmetrizeDist_comm] using hq)

/-- On a nonempty joincompact set $A$, the forward distance $d(x, A)$ is attained at some
$a \in A$. -/
theorem IsJoinCompact.exists_distPtSet_eq {d : X → X → ℝ} [IsT0QuasiMetric d]
    {A : Set X} (hA : IsJoinCompact d A) (x : X) :
    ∃ a ∈ A, d x a = distPtSet d x A := by
  obtain ⟨p₀, hp₀, hmin⟩ := hA.isCompact.exists_isMinOn (hA.nonempty.image (toSymm d))
    (continuous_symm_dist_right d x).continuousOn
  obtain ⟨a, ha, rfl⟩ := hp₀
  refine ⟨a, ha, le_antisymm ?_ (distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric d) ha)⟩
  refine le_csInf (hA.nonempty.image (d x ·)) ?_
  rintro _ ⟨b, hb, rfl⟩
  exact hmin (mem_image_of_mem (toSymm d) hb)

/-- On a nonempty joincompact set $A$, the backward distance $d(A, x)$ is attained at some
$a \in A$. -/
theorem IsJoinCompact.exists_distSetPt_eq {d : X → X → ℝ} [IsT0QuasiMetric d]
    {A : Set X} (hA : IsJoinCompact d A) (x : X) :
    ∃ a ∈ A, d a x = distSetPt d A x := by
  obtain ⟨p₀, hp₀, hmin⟩ := hA.isCompact.exists_isMinOn (hA.nonempty.image (toSymm d))
    (continuous_symm_dist_left d x).continuousOn
  obtain ⟨a, ha, rfl⟩ := hp₀
  refine ⟨a, ha, le_antisymm ?_ (distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric d) ha)⟩
  refine le_csInf (hA.nonempty.image (d · x)) ?_
  rintro _ ⟨b, hb, rfl⟩
  exact hmin (mem_image_of_mem (toSymm d) hb)

/-- On a nonempty joincompact set $A$, the symmetrized distance $d^s(x, A)$ is attained at some
$a \in A$. -/
theorem IsJoinCompact.exists_symmetrizeDist_distPtSet_eq {d : X → X → ℝ} [IsT0QuasiMetric d]
    {A : Set X} (hA : IsJoinCompact d A) (x : X) :
    ∃ a ∈ A, symmetrizeDist d x a = distPtSet (symmetrizeDist d) x A := by
  have hcont : Continuous (fun p : Symmetrized d ↦ dist (toSymm d x) p) :=
    continuous_const.dist continuous_id
  obtain ⟨p₀, hp₀, hmin⟩ := hA.isCompact.exists_isMinOn (hA.nonempty.image (toSymm d))
    hcont.continuousOn
  obtain ⟨a, ha, rfl⟩ := hp₀
  refine ⟨a, ha, le_antisymm ?_
    (distPtSet_le_of_mem (isQuasiPseudometric_symmetrizeDist
      IsT0QuasiMetric.isQuasiPseudometric).isPremetric ha)⟩
  refine le_csInf (hA.nonempty.image (symmetrizeDist d x ·)) ?_
  rintro _ ⟨b, hb, rfl⟩
  have hle : dist (toSymm d x) (toSymm d a) ≤ dist (toSymm d x) (toSymm d b) :=
    hmin (mem_image_of_mem (toSymm d) hb)
  simpa only [dist_toSymm] using hle

/-- The space $2^X_j$ of nonempty joincompact subsets of a $T_0$-quasi-metric space $(X, d)$. -/
@[ext]
structure JoinCompacts {X : Type u} (d : X → X → ℝ) [IsT0QuasiMetric d] : Type u where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Witness that `carrier` is nonempty and compact in `Metric.Symmetrized d`. -/
  isJoinCompact' : IsJoinCompact d carrier

namespace JoinCompacts

variable {X : Type u}

instance instSetLike {d : X → X → ℝ} [IsT0QuasiMetric d] : SetLike (JoinCompacts d) X where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

lemma coe_mk {d : X → X → ℝ} [IsT0QuasiMetric d] (A : Set X) (hA : IsJoinCompact d A) :
    ((mk A hA : JoinCompacts d) : Set X) = A := rfl

lemma isJoinCompact {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinCompacts d) :
    IsJoinCompact d (K : Set X) := K.isJoinCompact'

lemma nonempty {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinCompacts d) :
    (K : Set X).Nonempty := K.isJoinCompact'.nonempty

lemma isCompact {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinCompacts d) :
    IsCompact (toSymm d '' (K : Set X)) := K.isJoinCompact'.isCompact

lemma isBounded {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinCompacts d) :
    Bornology.IsBounded (toSymm d '' (K : Set X)) := K.isJoinCompact'.isBounded

/-- Singleton nonempty joincompact subset $\{x\}$. -/
@[expose] def singleton (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) : JoinCompacts d :=
  ⟨{x}, isJoinCompact_singleton d x⟩

@[simp, grind =]
lemma coe_singleton (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) :
    ((singleton d x : JoinCompacts d) : Set X) = {x} := rfl

end JoinCompacts

end JoinCompact

/-! ### Asymmetric Hausdorff Ultra-Quasi-Pseudometric -/

section QuasiHausdorff

variable {X : Type*}

/-- The asymmetric Hausdorff distance $H(A, B) = \max\bigl(\sup_{a \in A} d(a, B),\,
\sup_{b \in B} d(A, b)\bigr)$. Callers should guard boundedness in `Metric.Symmetrized d`
(e.g. via `Metric.IsJoinCompact`). -/
@[expose] noncomputable def quasiHausdorffDist (d : X → X → ℝ) (A B : Set X) : ℝ :=
  max (sSup ((fun a ↦ distPtSet d a B) '' A)) (sSup ((fun b ↦ distSetPt d A b) '' B))

lemma quasiHausdorffDist_def (d : X → X → ℝ) (A B : Set X) :
    quasiHausdorffDist d A B =
      max (sSup ((fun a ↦ distPtSet d a B) '' A)) (sSup ((fun b ↦ distSetPt d A b) '' B)) :=
  rfl

lemma quasiHausdorffDist_nonneg {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    (A B : Set X) : 0 ≤ quasiHausdorffDist d A B :=
  le_max_of_le_left (Real.sSup_nonneg fun _ ⟨a, _, ha⟩ ↦ ha ▸ distPtSet_nonneg hd a B)

@[simp, grind =]
lemma quasiHausdorffDist_singleton (d : X → X → ℝ) (x y : X) :
    quasiHausdorffDist d {x} {y} = d x y := by
  simp [quasiHausdorffDist_def]

@[simp, grind =]
lemma quasiHausdorffDist_dualPremetric (d : X → X → ℝ) (A B : Set X) :
    quasiHausdorffDist (QuasiUniformity.dualPremetric d) A B = quasiHausdorffDist d B A := by
  rw [quasiHausdorffDist_def, quasiHausdorffDist_def, max_comm]
  simp only [distPtSet_dualPremetric, distSetPt_dualPremetric]

lemma quasiHausdorffDist_self {d : X → X → ℝ} (hd : QuasiUniformity.IsPremetric d)
    {A : Set X} (hA : A.Nonempty) : quasiHausdorffDist d A A = 0 := by
  refine le_antisymm ?_ (quasiHausdorffDist_nonneg hd A A)
  rw [quasiHausdorffDist_def]
  refine max_le (csSup_le (hA.image _) ?_) (csSup_le (hA.image _) ?_)
  · rintro _ ⟨a, ha, rfl⟩; exact (distPtSet_eq_zero_of_mem hd ha).le
  · rintro _ ⟨a, ha, rfl⟩; exact (distSetPt_eq_zero_of_mem hd ha).le

/-- Boundedness of $a \mapsto d(a, B)$ on a $d^s$-bounded set $A$ when $B$ is nonempty. -/
theorem bddAbove_distPtSet_image {d : X → X → ℝ} [IsT0QuasiMetric d] {A B : Set X}
    (hAbdd : Bornology.IsBounded (toSymm d '' A)) (hB : B.Nonempty) :
    BddAbove ((fun a ↦ distPtSet d a B) '' A) := by
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, _⟩ := hA
    obtain ⟨b₀, hb₀⟩ := hB
    obtain ⟨R, hR⟩ := hAbdd.subset_closedBall (toSymm d a₀)
    refine ⟨max R 0 + symmetrizeDist d a₀ b₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have haR : dist (toSymm d a) (toSymm d a₀) ≤ R := by
      simpa using hR (mem_image_of_mem (toSymm d) ha)
    have htri := dist_triangle (toSymm d a) (toSymm d a₀) (toSymm d b₀)
    have hdab : d a b₀ ≤ dist (toSymm d a) (toSymm d b₀) := by
      rw [dist_toSymm]; exact le_symmetrizeDist_left d a b₀
    have hd0 : dist (toSymm d a₀) (toSymm d b₀) = symmetrizeDist d a₀ b₀ := dist_toSymm a₀ b₀
    exact (distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric d) hb₀).trans
      (hdab.trans (htri.trans (add_le_add (haR.trans (le_max_left R 0)) hd0.le)))
  · rw [not_nonempty_iff_eq_empty.mp hA, image_empty]
    exact bddAbove_empty

/-- Boundedness of $b \mapsto d(A, b)$ on a $d^s$-bounded set $B$ when $A$ is nonempty. -/
theorem bddAbove_distSetPt_image {d : X → X → ℝ} [IsT0QuasiMetric d] {A B : Set X}
    (hA : A.Nonempty) (hBbdd : Bornology.IsBounded (toSymm d '' B)) :
    BddAbove ((fun b ↦ distSetPt d A b) '' B) := by
  by_cases hB : B.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨b₀, _⟩ := hB
    obtain ⟨R, hR⟩ := hBbdd.subset_closedBall (toSymm d b₀)
    refine ⟨symmetrizeDist d a₀ b₀ + max R 0, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have hbR : dist (toSymm d b₀) (toSymm d b) ≤ R := by
      rw [dist_comm]; simpa using hR (mem_image_of_mem (toSymm d) hb)
    have htri := dist_triangle (toSymm d a₀) (toSymm d b₀) (toSymm d b)
    have hdab : d a₀ b ≤ dist (toSymm d a₀) (toSymm d b) := by
      rw [dist_toSymm]; exact le_symmetrizeDist_left d a₀ b
    have hd0 : dist (toSymm d a₀) (toSymm d b₀) = symmetrizeDist d a₀ b₀ := dist_toSymm a₀ b₀
    exact (distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric d) ha₀).trans
      (hdab.trans (htri.trans (add_le_add hd0.le (hbR.trans (le_max_left R 0)))))
  · rw [not_nonempty_iff_eq_empty.mp hB, image_empty]
    exact bddAbove_empty

lemma distPtSet_le_quasiHausdorffDist {d : X → X → ℝ} [IsT0QuasiMetric d]
    {A B : Set X} (hAbdd : Bornology.IsBounded (toSymm d '' A)) (hB : B.Nonempty)
    {a : X} (ha : a ∈ A) :
    distPtSet d a B ≤ quasiHausdorffDist d A B :=
  (le_csSup (bddAbove_distPtSet_image hAbdd hB) ⟨a, ha, rfl⟩).trans (le_max_left _ _)

lemma distSetPt_le_quasiHausdorffDist {d : X → X → ℝ} [IsT0QuasiMetric d]
    {A B : Set X} (hA : A.Nonempty) (hBbdd : Bornology.IsBounded (toSymm d '' B))
    {b : X} (hb : b ∈ B) :
    distSetPt d A b ≤ quasiHausdorffDist d A B :=
  (le_csSup (bddAbove_distSetPt_image hA hBbdd) ⟨b, hb, rfl⟩).trans (le_max_right _ _)

lemma quasiHausdorffDist_le_of_forall {d : X → X → ℝ} {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ}
    (h1 : ∀ a ∈ A, distPtSet d a B ≤ r) (h2 : ∀ b ∈ B, distSetPt d A b ≤ r) :
    quasiHausdorffDist d A B ≤ r :=
  max_le (csSup_le (hA.image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ h1 a ha)
    (csSup_le (hB.image _) fun _ ⟨b, hb, h⟩ ↦ h ▸ h2 b hb)

/-- Strong triangle inequality for `Metric.quasiHausdorffDist` on nonempty $d^s$-bounded sets:
$H(A, C) \le \max(H(A, B), H(B, C))$. -/
theorem quasiHausdorffDist_triangle_max {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {A B C : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAbdd : Bornology.IsBounded (toSymm d '' A))
    (hBbdd : Bornology.IsBounded (toSymm d '' B))
    (hCbdd : Bornology.IsBounded (toSymm d '' C)) :
    quasiHausdorffDist d A C ≤ max (quasiHausdorffDist d A B) (quasiHausdorffDist d B C) := by
  refine quasiHausdorffDist_le_of_forall hA hC (fun a ha ↦ ?_) (fun c hc ↦ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have haB : distPtSet d a B ≤ quasiHausdorffDist d A B :=
      distPtSet_le_quasiHausdorffDist hAbdd hB ha
    obtain ⟨b, hb, hab⟩ := exists_lt_of_distPtSet_lt hB (lt_add_of_pos_right _ hε)
    have hbC : distPtSet d b C ≤ quasiHausdorffDist d B C :=
      distPtSet_le_quasiHausdorffDist hBbdd hC hb
    obtain ⟨c, hc, hbc⟩ := exists_lt_of_distPtSet_lt hC (lt_add_of_pos_right _ hε)
    calc distPtSet d a C
      _ ≤ d a c := distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric d) hc
      _ ≤ max (d a b) (d b c) := hd.triangle_max a b c
      _ ≤ max (distPtSet d a B + ε) (distPtSet d b C + ε) := max_le_max hab.le hbc.le
      _ ≤ max (quasiHausdorffDist d A B + ε) (quasiHausdorffDist d B C + ε) :=
          max_le_max (add_le_add haB le_rfl) (add_le_add hbC le_rfl)
      _ = max (quasiHausdorffDist d A B) (quasiHausdorffDist d B C) + ε := max_add_add_right _ _ _
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcB : distSetPt d B c ≤ quasiHausdorffDist d B C :=
      distSetPt_le_quasiHausdorffDist hB hCbdd hc
    obtain ⟨b, hb, hbc⟩ := exists_lt_of_distSetPt_lt hB (lt_add_of_pos_right _ hε)
    have hbA : distSetPt d A b ≤ quasiHausdorffDist d A B :=
      distSetPt_le_quasiHausdorffDist hA hBbdd hb
    obtain ⟨a, ha, hab⟩ := exists_lt_of_distSetPt_lt hA (lt_add_of_pos_right _ hε)
    calc distSetPt d A c
      _ ≤ d a c := distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric d) ha
      _ ≤ max (d a b) (d b c) := hd.triangle_max a b c
      _ ≤ max (distSetPt d A b + ε) (distSetPt d B c + ε) := max_le_max hab.le hbc.le
      _ ≤ max (quasiHausdorffDist d A B + ε) (quasiHausdorffDist d B C + ε) :=
          max_le_max (add_le_add hbA le_rfl) (add_le_add hcB le_rfl)
      _ = max (quasiHausdorffDist d A B) (quasiHausdorffDist d B C) + ε := max_add_add_right _ _ _

/-- On `JoinCompacts d`, `quasiHausdorffDist d` is an ultra-quasi-pseudometric. -/
theorem isUltraQuasiPseudometric_joinCompacts (d : X → X → ℝ) [IsT0UltraQuasiMetric d] :
    IsUltraQuasiPseudometric (fun K₁ K₂ : JoinCompacts d ↦ quasiHausdorffDist d K₁ K₂) :=
  ⟨⟨fun _ _ ↦ quasiHausdorffDist_nonneg (IsT0QuasiMetric.isPremetric d) _ _,
    fun K ↦ quasiHausdorffDist_self (IsT0QuasiMetric.isPremetric d) K.nonempty⟩,
    fun K₁ K₂ K₃ ↦ quasiHausdorffDist_triangle_max K₁.nonempty K₂.nonempty K₃.nonempty
      K₁.isBounded K₂.isBounded K₃.isBounded⟩

private lemma distPtSet_le_infDist_symm {d : X → X → ℝ} [IsT0QuasiMetric d]
    (x : X) {T : Set X} (hT : T.Nonempty) :
    distPtSet d x T ≤ infDist (toSymm d x) (toSymm d '' T) := by
  rw [Metric.infDist_eq_iInf]
  have := (hT.image (toSymm d)).to_subtype
  refine le_ciInf fun p ↦ ?_
  obtain ⟨t, ht, hpt⟩ := p.property
  rw [← hpt, dist_toSymm]
  exact (distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric d) ht).trans
    (le_symmetrizeDist_left d x t)

private lemma distSetPt_le_infDist_symm {d : X → X → ℝ} [IsT0QuasiMetric d]
    {S : Set X} (hS : S.Nonempty) (y : X) :
    distSetPt d S y ≤ infDist (toSymm d y) (toSymm d '' S) := by
  rw [Metric.infDist_eq_iInf]
  have := (hS.image (toSymm d)).to_subtype
  refine le_ciInf fun p ↦ ?_
  obtain ⟨s, hs, hps⟩ := p.property
  rw [← hps, dist_toSymm]
  exact (distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric d) hs).trans
    (le_symmetrizeDist_right d y s)

/-- Comparison between the symmetrized asymmetric Hausdorff distance and the metric Hausdorff
distance on `Metric.Symmetrized d` for nonempty $d^s$-bounded sets. -/
theorem symmetrizeDist_quasiHausdorffDist_le_hausdorffDist {d : X → X → ℝ} [IsT0QuasiMetric d]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAbdd : Bornology.IsBounded (toSymm d '' A))
    (hBbdd : Bornology.IsBounded (toSymm d '' B)) :
    symmetrizeDist (quasiHausdorffDist d) A B ≤ hausdorffDist (toSymm d '' A) (toSymm d '' B) := by
  have hed : hausdorffEDist (toSymm d '' A) (toSymm d '' B) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hA.image _) (hB.image _) hAbdd hBbdd
  have hed' : hausdorffEDist (toSymm d '' B) (toSymm d '' A) ≠ ⊤ := by
    rw [hausdorffEDist_comm]; exact hed
  have hle : ∀ S T : Set X, S.Nonempty → T.Nonempty →
      hausdorffEDist (toSymm d '' S) (toSymm d '' T) ≠ ⊤ →
      quasiHausdorffDist d S T ≤ hausdorffDist (toSymm d '' S) (toSymm d '' T) := by
    intro S T hS hT hfin
    refine quasiHausdorffDist_le_of_forall hS hT (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · exact (distPtSet_le_infDist_symm s hT).trans
        (infDist_le_hausdorffDist_of_mem (mem_image_of_mem (toSymm d) hs) hfin)
    · refine (distSetPt_le_infDist_symm hS t).trans ?_
      rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem (mem_image_of_mem (toSymm d) ht)
        (by rw [hausdorffEDist_comm]; exact hfin)
  exact max_le (hle A B hA hB hed)
    ((hle B A hB hA hed').trans_eq hausdorffDist_comm)

end QuasiHausdorff

/-! ### Künzi's Class $S_{\mathrm{cl}}$ and $T_0$ Separation -/

section JoinBiClosed

variable {X : Type*}

/-- Künzi's class $S_{\mathrm{cl}}$: subsets $A \subseteq X$ equal to the intersection of their
closures in the forward topology $\tau(d)$ and backward topology $\tau(d^{-1})$. -/
@[expose] def IsJoinBiClosed (d : X → X → ℝ) (A : Set X) : Prop :=
  A = (@closure X (weakMetricTopology d) A) ∩
    (@closure X (weakMetricTopology (QuasiUniformity.dualPremetric d)) A)

lemma isJoinBiClosed_def (d : X → X → ℝ) (A : Set X) :
    IsJoinBiClosed d A =
      (A = (@closure X (weakMetricTopology d) A) ∩
        (@closure X (weakMetricTopology (QuasiUniformity.dualPremetric d)) A)) := rfl

/-- Closure membership in `Metric.weakMetricTopology d` is equivalent to $d(x, A) = 0$ when
$A$ is nonempty and $d$ is a quasi-pseudometric. -/
theorem mem_closure_weakMetricTopology_iff_distPtSet_eq_zero {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) {A : Set X} (hA : A.Nonempty) (x : X) :
    x ∈ @closure X (weakMetricTopology d) A ↔ distPtSet d x A = 0 := by
  let _ : TopologicalSpace X := weakMetricTopology d
  rw [mem_closure_iff_nhds]
  constructor
  · intro h
    refine le_antisymm ?_ (distPtSet_nonneg hd.isPremetric x A)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, haN, haA⟩ := h _ ((mem_nhds_weakMetricTopology_iff hd).mpr ⟨ε, hε, Subset.rfl⟩)
    exact (distPtSet_le_of_mem hd.isPremetric haA).trans
      ((QuasiUniformity.mem_forwardOpenBall.mp haN).le.trans (by simp))
  · intro h0 N hN
    obtain ⟨r, hr, hrN⟩ := (mem_nhds_weakMetricTopology_iff hd).mp hN
    obtain ⟨a, haA, har⟩ := exists_lt_of_distPtSet_lt hA (h0 ▸ hr)
    exact ⟨a, hrN har, haA⟩

/-- Backward closure membership in $\tau(d^{-1})$ is equivalent to $d(A, x) = 0$ when $A$ is
nonempty and $d$ is a quasi-pseudometric. -/
theorem mem_closure_dual_weakMetricTopology_iff_distSetPt_eq_zero {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) {A : Set X} (hA : A.Nonempty) (x : X) :
    x ∈ @closure X (weakMetricTopology (QuasiUniformity.dualPremetric d)) A ↔
      distSetPt d A x = 0 :=
  mem_closure_weakMetricTopology_iff_distPtSet_eq_zero
    ⟨QuasiUniformity.isPremetric_dualPremetric_iff.mpr hd.1,
      fun a b c ↦ by simp only [QuasiUniformity.dualPremetric_apply]; linarith [hd.2 c b a]⟩
    hA x

/-- Characterization of $A \in S_{\mathrm{cl}}$ for a nonempty subset $A$ via point-set
distances: $x \in A$ whenever $d(x, A) = 0$ and $d(A, x) = 0$. -/
theorem isJoinBiClosed_iff_forall_dist_eq_zero {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) {A : Set X} (hA : A.Nonempty) :
    IsJoinBiClosed d A ↔ ∀ x : X, distPtSet d x A = 0 → distSetPt d A x = 0 → x ∈ A := by
  rw [isJoinBiClosed_def]
  constructor
  · intro h x hx₁ hx₂
    rw [h]
    exact ⟨(mem_closure_weakMetricTopology_iff_distPtSet_eq_zero hd hA x).mpr hx₁,
      (mem_closure_dual_weakMetricTopology_iff_distSetPt_eq_zero hd hA x).mpr hx₂⟩
  · intro h
    refine Subset.antisymm (fun a ha ↦ ⟨?_, ?_⟩) (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    · let _ := weakMetricTopology d
      exact subset_closure ha
    · let _ := weakMetricTopology (QuasiUniformity.dualPremetric d)
      exact subset_closure ha
    · exact h x
        ((mem_closure_weakMetricTopology_iff_distPtSet_eq_zero hd hA x).mp hx₁)
        ((mem_closure_dual_weakMetricTopology_iff_distSetPt_eq_zero hd hA x).mp hx₂)

/-- Every singleton $\{x\}$ in a $T_0$-quasi-metric space belongs to $S_{\mathrm{cl}}$. -/
theorem isJoinBiClosed_singleton {d : X → X → ℝ} [hd : IsT0QuasiMetric d] (x : X) :
    IsJoinBiClosed d ({x} : Set X) :=
  (isJoinBiClosed_iff_forall_dist_eq_zero hd.isQuasiPseudometric (singleton_nonempty x)).mpr
    fun y h1 h2 ↦ by
      simp only [distPtSet_singleton, distSetPt_singleton] at h1 h2
      exact IsT0QuasiMetric.eq_of_eq_zero h1 h2

/-- **Künzi–Ryser $T_0$-separation on $S_{\mathrm{cl}}$**: if $A, B \in S_{\mathrm{cl}}$ are
nonempty $d^s$-bounded sets with $H(A, B) = 0$ and $H(B, A) = 0$, then $A = B$. -/
theorem eq_of_quasiHausdorffDist_eq_zero {d : X → X → ℝ} [hd : IsT0QuasiMetric d]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAbdd : Bornology.IsBounded (toSymm d '' A))
    (hBbdd : Bornology.IsBounded (toSymm d '' B))
    (hAcl : IsJoinBiClosed d A) (hBcl : IsJoinBiClosed d B)
    (hAB : quasiHausdorffDist d A B = 0) (hBA : quasiHausdorffDist d B A = 0) : A = B := by
  have hBiff := (isJoinBiClosed_iff_forall_dist_eq_zero hd.isQuasiPseudometric hB).mp hBcl
  have hAiff := (isJoinBiClosed_iff_forall_dist_eq_zero hd.isQuasiPseudometric hA).mp hAcl
  refine Subset.antisymm (fun a ha ↦ hBiff a ?_ ?_) (fun b hb ↦ hAiff b ?_ ?_)
  · exact le_antisymm ((distPtSet_le_quasiHausdorffDist hAbdd hB ha).trans_eq hAB)
      (distPtSet_nonneg hd.isPremetric a B)
  · exact le_antisymm ((distSetPt_le_quasiHausdorffDist hB hAbdd ha).trans_eq hBA)
      (distSetPt_nonneg hd.isPremetric B a)
  · exact le_antisymm ((distPtSet_le_quasiHausdorffDist hBbdd hA hb).trans_eq hBA)
      (distPtSet_nonneg hd.isPremetric b A)
  · exact le_antisymm ((distSetPt_le_quasiHausdorffDist hA hBbdd hb).trans_eq hAB)
      (distSetPt_nonneg hd.isPremetric A b)

/-- Joincompact subsets belonging to $S_{\mathrm{cl}}$ on a $T_0$-quasi-metric space. -/
@[ext]
structure JoinBiClosedCompacts {X : Type u} (d : X → X → ℝ) [IsT0QuasiMetric d] : Type u where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Witness that `carrier` is nonempty and compact in `Metric.Symmetrized d`. -/
  isJoinCompact' : IsJoinCompact d carrier
  /-- Witness that `carrier` belongs to $S_{\mathrm{cl}}$. -/
  isJoinBiClosed' : IsJoinBiClosed d carrier

namespace JoinBiClosedCompacts

variable {X : Type u}

instance instSetLike {d : X → X → ℝ} [IsT0QuasiMetric d] :
    SetLike (JoinBiClosedCompacts d) X where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

lemma isJoinCompact {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinBiClosedCompacts d) :
    IsJoinCompact d (K : Set X) := K.isJoinCompact'

lemma isJoinBiClosed {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinBiClosedCompacts d) :
    IsJoinBiClosed d (K : Set X) := K.isJoinBiClosed'

lemma nonempty {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinBiClosedCompacts d) :
    (K : Set X).Nonempty := K.isJoinCompact'.nonempty

lemma isBounded {d : X → X → ℝ} [IsT0QuasiMetric d] (K : JoinBiClosedCompacts d) :
    Bornology.IsBounded (toSymm d '' (K : Set X)) := K.isJoinCompact'.isBounded

/-- Singleton element $\{x\}$ of `JoinBiClosedCompacts d`. -/
@[expose] def singleton (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) : JoinBiClosedCompacts d :=
  ⟨{x}, isJoinCompact_singleton d x, isJoinBiClosed_singleton x⟩

@[simp, grind =]
lemma coe_singleton (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) :
    ((singleton d x : JoinBiClosedCompacts d) : Set X) = {x} := rfl

end JoinBiClosedCompacts

/-- On `JoinBiClosedCompacts d`, `quasiHausdorffDist d` is a $T_0$-ultra-quasi-metric. -/
instance instIsT0UltraQuasiMetricJoinBiClosedCompacts {X : Type u} (d : X → X → ℝ)
    [IsT0UltraQuasiMetric d] :
    IsT0UltraQuasiMetric (fun K₁ K₂ : JoinBiClosedCompacts d ↦ quasiHausdorffDist d K₁ K₂) := by
  refine isT0UltraQuasiMetric_iff.mpr ⟨⟨⟨fun _ _ ↦
    quasiHausdorffDist_nonneg (IsT0QuasiMetric.isPremetric d) _ _,
    fun K ↦ quasiHausdorffDist_self (IsT0QuasiMetric.isPremetric d) K.nonempty⟩,
    fun K₁ K₂ K₃ ↦ quasiHausdorffDist_triangle_max K₁.nonempty K₂.nonempty K₃.nonempty
      K₁.isBounded K₂.isBounded K₃.isBounded⟩, ?_⟩
  intro K₁ K₂ h₁₂ h₂₁
  exact SetLike.coe_injective (eq_of_quasiHausdorffDist_eq_zero K₁.nonempty K₂.nonempty
    K₁.isBounded K₂.isBounded K₁.isJoinBiClosed K₂.isJoinBiClosed h₁₂ h₂₁)

/-- On Bonsangue's space $(\mathbb{R}_{\ge 0}, n)$, $A = \{0, 2\}$ and $B = \{0, 1, 2\}$ are
distinct nonempty joincompact sets with $H(A, B) = 0$ and $H(B, A) = 0$; in particular, $H$ fails
the $T_0$ separation axiom on `JoinCompacts bonsangueDist`. -/
theorem not_isT0QuasiMetric_joinCompacts_bonsangueDist :
    ∃ K₁ K₂ : JoinCompacts bonsangueDist, K₁ ≠ K₂ ∧
      quasiHausdorffDist bonsangueDist K₁ K₂ = 0 ∧
      quasiHausdorffDist bonsangueDist K₂ K₁ = 0 := by
  let A : Set ℝ≥0 := {0, 2}
  let B : Set ℝ≥0 := {0, 1, 2}
  have hAc : IsJoinCompact bonsangueDist A := by
    refine ⟨⟨0, by simp [A]⟩, ?_⟩
    have himg : toSymm bonsangueDist '' A = {toSymm bonsangueDist 0, toSymm bonsangueDist 2} := by
      ext p; simp [A]
    rw [himg]
    exact isCompact_singleton.insert _
  have hBc : IsJoinCompact bonsangueDist B := by
    refine ⟨⟨0, by simp [B]⟩, ?_⟩
    have himg : toSymm bonsangueDist '' B =
        {toSymm bonsangueDist 0, toSymm bonsangueDist 1, toSymm bonsangueDist 2} := by
      ext p; simp [B]
    rw [himg]
    exact (isCompact_singleton.insert _).insert _
  let K₁ : JoinCompacts bonsangueDist := ⟨A, hAc⟩
  let K₂ : JoinCompacts bonsangueDist := ⟨B, hBc⟩
  refine ⟨K₁, K₂, fun h ↦ ?_, ?_, ?_⟩
  · have h1B : (1 : ℝ≥0) ∈ (K₂ : Set ℝ≥0) := by change (1 : ℝ≥0) ∈ B; simp [B]
    rw [← h] at h1B
    have h1A : (1 : ℝ≥0) ∈ A := h1B
    simp [A] at h1A
  · refine le_antisymm (quasiHausdorffDist_le_of_forall K₁.nonempty K₂.nonempty
      (fun a ha ↦ ?_) (fun b hb ↦ ?_))
      (quasiHausdorffDist_nonneg (IsT0QuasiMetric.isPremetric bonsangueDist) _ _)
    · rcases (ha : a ∈ A) with rfl | rfl <;>
        exact (distPtSet_eq_zero_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change _ ∈ B; simp [B])).le
    · rcases (hb : b ∈ B) with rfl | rfl | rfl
      · exact (distSetPt_eq_zero_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change _ ∈ A; simp [A])).le
      · exact (distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change (0 : ℝ≥0) ∈ A; simp [A] : (0 : ℝ≥0) ∈ (K₁ : Set ℝ≥0))).trans_eq
          (bonsangueDist_eq_zero_of_le (by norm_num))
      · exact (distSetPt_eq_zero_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change _ ∈ A; simp [A])).le
  · refine le_antisymm (quasiHausdorffDist_le_of_forall K₂.nonempty K₁.nonempty
      (fun b hb ↦ ?_) (fun a ha ↦ ?_))
      (quasiHausdorffDist_nonneg (IsT0QuasiMetric.isPremetric bonsangueDist) _ _)
    · rcases (hb : b ∈ B) with rfl | rfl | rfl
      · exact (distPtSet_eq_zero_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change _ ∈ A; simp [A])).le
      · exact (distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change (2 : ℝ≥0) ∈ A; simp [A] : (2 : ℝ≥0) ∈ (K₁ : Set ℝ≥0))).trans_eq
          (bonsangueDist_eq_zero_of_le (by norm_num))
      · exact (distPtSet_eq_zero_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change _ ∈ A; simp [A])).le
    · rcases (ha : a ∈ A) with rfl | rfl <;>
        exact (distSetPt_eq_zero_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
          (by change _ ∈ B; simp [B])).le

end JoinBiClosed

end PaperLib.Metric
