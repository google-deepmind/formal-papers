module

public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Join Metric and Bounded Metric Truncation for Metrizable Joins

This module constructs Melikhov's four-branch join metric on the metrizable join
$M \star N = M \sqcup (M \times (-1, 1) \times N) \sqcup N$ from unit-bounded metric
truncations $d^{\le 1}(x, y) = \min(d(x, y), 1)$, proves its metric axioms and boundedness, and
establishes the explicit metric convergence characterizations at the endpoints and interior.

## Main declarations

- `Metric.unitBoundedDist`, `Metric.unitBoundedMetricSpace`: unit-bounded metric truncation
  preserving the metric topology.
- `TopologicalSpace.MetrizableJoin`, `TopologicalSpace.MetrizableJoin.left`,
  `TopologicalSpace.MetrizableJoin.mid`, `TopologicalSpace.MetrizableJoin.right`,
  `TopologicalSpace.MetrizableJoin.coord`, `TopologicalSpace.MetrizableJoin.map`,
  `TopologicalSpace.MetrizableJoin.leftProj`, `TopologicalSpace.MetrizableJoin.rightProj`: the
  join carrier, coordinate projections, and functorial map.
- `TopologicalSpace.MetrizableJoin.joinDist`, `TopologicalSpace.MetrizableJoin.joinMetricSpace`,
  `TopologicalSpace.MetrizableJoin.tendsto_joinMetric_left_iff`,
  `TopologicalSpace.MetrizableJoin.tendsto_joinMetric_right_iff`,
  `TopologicalSpace.MetrizableJoin.tendsto_joinMetric_mid_iff`: the four-branch join metric, its
  induced `MetricSpace`, and its sequence-convergence characterizations.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology

universe u v

/-! ### 1. Unit-Bounded Metric Truncation -/

section BoundedMetric

namespace Metric

/-- Unit-bounded truncation $d^{\le 1}(x, y) := \min(d(x, y), 1)$ on a pseudometric space. -/
def unitBoundedDist {X : Type*} [PseudoMetricSpace X] (x y : X) : ℝ :=
  min (dist x y) 1

lemma unitBoundedDist_def {X : Type*} [PseudoMetricSpace X] (x y : X) :
    unitBoundedDist x y = min (dist x y) 1 := by rfl

@[simp, grind =] lemma unitBoundedDist_self {X : Type*} [PseudoMetricSpace X] (x : X) :
    unitBoundedDist x x = 0 := by
  simp [unitBoundedDist_def]

lemma unitBoundedDist_nonneg {X : Type*} [PseudoMetricSpace X] (x y : X) :
    0 ≤ unitBoundedDist x y :=
  le_min dist_nonneg zero_le_one

lemma unitBoundedDist_le_one {X : Type*} [PseudoMetricSpace X] (x y : X) :
    unitBoundedDist x y ≤ 1 :=
  min_le_right _ _

lemma unitBoundedDist_le_dist {X : Type*} [PseudoMetricSpace X] (x y : X) :
    unitBoundedDist x y ≤ dist x y :=
  min_le_left _ _

lemma unitBoundedDist_comm {X : Type*} [PseudoMetricSpace X] (x y : X) :
    unitBoundedDist x y = unitBoundedDist y x := by
  simp [unitBoundedDist_def, dist_comm]

lemma unitBoundedDist_triangle {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    unitBoundedDist x z ≤ unitBoundedDist x y + unitBoundedDist y z := by
  dsimp [unitBoundedDist]
  rcases le_total (dist x y) 1 with hxy | hxy <;> rcases le_total (dist y z) 1 with hyz | hyz
  · rw [min_eq_left hxy, min_eq_left hyz]
    exact (min_le_left _ _).trans (dist_triangle x y z)
  · rw [min_eq_right hyz]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min dist_nonneg zero_le_one))
  · rw [min_eq_right hxy]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min dist_nonneg zero_le_one))
  · rw [min_eq_right hxy, min_eq_right hyz]
    exact (min_le_right _ _).trans (by norm_num)

lemma unitBoundedDist_eq_zero {X : Type*} [MetricSpace X] {x y : X} :
    unitBoundedDist x y = 0 ↔ x = y := by
  rw [unitBoundedDist_def, min_eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact dist_eq_zero.mp h
    · norm_num at h
  · rintro rfl
    exact Or.inl ⟨dist_self x, by norm_num⟩

/-- Metric space structure on `X` induced by `Metric.unitBoundedDist`, inducing the same topology as
the ambient `MetricSpace X` and bounded by `1`. -/
@[instance_reducible]
noncomputable def unitBoundedMetricSpace (X : Type*) [MetricSpace X] : MetricSpace X :=
  MetricSpace.ofDistTopology unitBoundedDist unitBoundedDist_self unitBoundedDist_comm
    unitBoundedDist_triangle
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := hs x hx
        refine ⟨min ε 1, lt_min hε one_pos, fun y hy ↦ hball ?_⟩
        obtain ⟨hyε, hy1⟩ := lt_min_iff.mp hy
        rcases le_total (dist x y) 1 with hxy | hxy
        · rw [unitBoundedDist_def, min_eq_left hxy] at hyε
          exact mem_ball.mpr (by rw [dist_comm]; exact hyε)
        · exact False.elim (not_lt_of_ge (by simp [unitBoundedDist_def, hxy]) hy1)
      · obtain ⟨ε, hε, hball⟩ := hs x hx
        exact ⟨ε, hε, fun y hy ↦ hball y (lt_of_le_of_lt (unitBoundedDist_le_dist x y)
          (by simpa [mem_ball, dist_comm] using hy))⟩)
    (fun _ _ h ↦ unitBoundedDist_eq_zero.mp h)

lemma unitBoundedMetricSpace_dist_eq {X : Type*} [MetricSpace X] (x y : X) :
    @dist X (unitBoundedMetricSpace X).toDist x y = unitBoundedDist x y := by rfl

lemma unitBoundedMetricSpace_dist_le_one {X : Type*} [MetricSpace X] (x y : X) :
    @dist X (unitBoundedMetricSpace X).toDist x y ≤ 1 :=
  unitBoundedDist_le_one x y

lemma tendsto_unitBoundedDist_zero_iff {X : Type*} [MetricSpace X] {u : ℕ → X} {x : X} :
    Tendsto (fun k ↦ unitBoundedDist x (u k)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 x) := by
  have hbound : (unitBoundedMetricSpace X).toUniformSpace.toTopologicalSpace =
      (inferInstance : MetricSpace X).toUniformSpace.toTopologicalSpace := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : @Tendsto ℕ X u atTop
        (@nhds X (unitBoundedMetricSpace X).toUniformSpace.toTopologicalSpace x) :=
      (@tendsto_iff_dist_tendsto_zero X ℕ
        (unitBoundedMetricSpace X).toPseudoMetricSpace u atTop x).mpr
        (by
          change Tendsto (fun k ↦ unitBoundedDist (u k) x) atTop (𝓝 0)
          simpa [unitBoundedDist_comm] using h)
    exact hbound ▸ h'
  · have h' : Tendsto (fun k ↦ @dist X (unitBoundedMetricSpace X).toDist (u k) x) atTop (𝓝 0) :=
      (@tendsto_iff_dist_tendsto_zero X ℕ
        (unitBoundedMetricSpace X).toPseudoMetricSpace u atTop x).mp
        (hbound ▸ h)
    change Tendsto (fun k ↦ unitBoundedDist (u k) x) atTop (𝓝 0) at h'
    simpa [unitBoundedDist_comm] using h'

end Metric

end BoundedMetric

/-! ### 2. The Metrizable Join Type, Coordinates, and Functorial Map -/

namespace TopologicalSpace

/-- Underlying set of the **metrizable join** $M \star N$:
$M \sqcup (M \times (-1, 1) \times N) \sqcup N$. -/
inductive MetrizableJoin (M : Type u) (N : Type v) : Type max u v
  | left : M → MetrizableJoin M N
  | mid : M → Ioo (-1 : ℝ) 1 → N → MetrizableJoin M N
  | right : N → MetrizableJoin M N

namespace MetrizableJoin

section Constructors

variable {M : Type u} {N : Type v}

lemma left_inj {m₁ m₂ : M} : (left m₁ : MetrizableJoin M N) = left m₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ by cases h; rfl, congrArg left⟩

lemma right_inj {n₁ n₂ : N} : (right n₁ : MetrizableJoin M N) = right n₂ ↔ n₁ = n₂ :=
  ⟨fun h ↦ by cases h; rfl, congrArg right⟩

lemma mid_inj {m₁ m₂ : M} {s₁ s₂ : Ioo (-1 : ℝ) 1} {n₁ n₂ : N} :
    (mid m₁ s₁ n₁ : MetrizableJoin M N) = mid m₂ s₂ n₂ ↔ m₁ = m₂ ∧ s₁ = s₂ ∧ n₁ = n₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨hm, hs, hn⟩ ↦ by subst hm; subst hs; subst hn; rfl⟩

lemma left_ne_right (m : M) (n : N) : (left m : MetrizableJoin M N) ≠ right n := by
  intro h; cases h

lemma left_ne_mid (m₁ m₂ : M) (s : Ioo (-1 : ℝ) 1) (n : N) :
    (left m₁ : MetrizableJoin M N) ≠ mid m₂ s n := by
  intro h; cases h

lemma right_ne_mid (n₁ : N) (m : M) (s : Ioo (-1 : ℝ) 1) (n₂ : N) :
    (right n₁ : MetrizableJoin M N) ≠ mid m s n₂ := by
  intro h; cases h

/-- Vertical coordinate $s \in [-1, 1]$ of a point in $M \star N$. -/
def coord : MetrizableJoin M N → ℝ
  | left _ => 1
  | mid _ s _ => s.val
  | right _ => -1

@[simp, grind =] lemma coord_left (m : M) : (left m : MetrizableJoin M N).coord = 1 := by rfl

@[simp, grind =] lemma coord_right (n : N) : (right n : MetrizableJoin M N).coord = -1 := by rfl

@[simp, grind =] lemma coord_mid (m : M) (s : Ioo (-1 : ℝ) 1) (n : N) :
    (mid m s n : MetrizableJoin M N).coord = s.val := by rfl

lemma neg_one_le_coord (p : MetrizableJoin M N) : -1 ≤ p.coord := by
  cases p with
  | left => norm_num
  | mid _ s _ => exact s.property.1.le
  | right => norm_num

lemma coord_le_one (p : MetrizableJoin M N) : p.coord ≤ 1 := by
  cases p with
  | left => norm_num
  | mid _ s _ => exact s.property.2.le
  | right => norm_num

/-- Left-factor projection on `M ⋆ N` using fallback `m₀ : M` on the right summand `right n`. -/
def leftProj (m₀ : M) : MetrizableJoin M N → M
  | left m => m
  | mid m _ _ => m
  | right _ => m₀

/-- Right-factor projection on `M ⋆ N` using fallback `n₀ : N` on the left summand `left m`. -/
def rightProj (n₀ : N) : MetrizableJoin M N → N
  | left _ => n₀
  | mid _ _ n => n
  | right n => n

@[simp, grind =] lemma leftProj_left (m₀ m : M) :
    (left m : MetrizableJoin M N).leftProj m₀ = m := by rfl

@[simp, grind =] lemma leftProj_mid (m₀ m : M) (s : Ioo (-1 : ℝ) 1)
    (n : N) : (mid m s n : MetrizableJoin M N).leftProj m₀ = m := by rfl

@[simp, grind =] lemma leftProj_right (m₀ : M) (n : N) :
    (right n : MetrizableJoin M N).leftProj m₀ = m₀ := by rfl

@[simp, grind =] lemma rightProj_right (n₀ n : N) :
    (right n : MetrizableJoin M N).rightProj n₀ = n := by rfl

@[simp, grind =] lemma rightProj_mid (n₀ : N) (m : M)
    (s : Ioo (-1 : ℝ) 1) (n : N) : (mid m s n : MetrizableJoin M N).rightProj n₀ = n := by rfl

@[simp, grind =] lemma rightProj_left (n₀ : N) (m : M) :
    (left m : MetrizableJoin M N).rightProj n₀ = n₀ := by rfl

/-- Functorial join map $f \star g : M \star N \to M' \star N'$. -/
def map {M' N' : Type*} (f : M → M') (g : N → N') : MetrizableJoin M N → MetrizableJoin M' N'
  | left m => left (f m)
  | mid m s n => mid (f m) s (g n)
  | right n => right (g n)

@[simp, grind =] lemma map_left {M' N' : Type*} (f : M → M') (g : N → N') (m : M) :
    map f g (left m) = left (f m) := by rfl

@[simp, grind =] lemma map_right {M' N' : Type*} (f : M → M') (g : N → N') (n : N) :
    map f g (right n) = right (g n) := by rfl

@[simp, grind =] lemma map_mid {M' N' : Type*} (f : M → M') (g : N → N') (m : M)
    (s : Ioo (-1 : ℝ) 1) (n : N) : map f g (mid m s n) = mid (f m) s (g n) := by rfl

@[simp, grind =] lemma map_id : map (id : M → M) (id : N → N) = id := by
  ext p
  cases p <;> rfl

lemma map_comp {M' N' M'' N'' : Type*} (f' : M' → M'') (g' : N' → N'')
    (f : M → M') (g : N → N') :
    map (f' ∘ f) (g' ∘ g) = map f' g' ∘ map f g := by
  ext p
  cases p <;> rfl

@[simp] lemma leftProj_map {M' N' : Type*} (f : M → M') (g : N → N') (m₀ : M)
    (p : MetrizableJoin M N) : (map f g p).leftProj (f m₀) = f (p.leftProj m₀) := by
  cases p <;> rfl

@[simp] lemma rightProj_map {M' N' : Type*} (f : M → M') (g : N → N') (n₀ : N)
    (p : MetrizableJoin M N) : (map f g p).rightProj (g n₀) = g (p.rightProj n₀) := by
  cases p <;> rfl

@[simp] lemma coord_map {M' N' : Type*} (f : M → M') (g : N → N') (p : MetrizableJoin M N) :
    (map f g p).coord = p.coord := by
  cases p <;> rfl

lemma map_injective {M' N' : Type*} {f : M → M'} {g : N → N'}
    (hf : Injective f) (hg : Injective g) : Injective (map f g) := by
  intro p₁ p₂ h
  rcases p₁ with m₁ | ⟨m₁, s₁, n₁⟩ | n₁ <;> rcases p₂ with m₂ | ⟨m₂, s₂, n₂⟩ | n₂
  · exact congrArg left (hf (left_inj.mp h))
  · exact False.elim (left_ne_mid _ _ _ _ h)
  · exact False.elim (left_ne_right _ _ h)
  · exact False.elim (left_ne_mid _ _ _ _ h.symm)
  · obtain ⟨hm, hs, hn⟩ := mid_inj.mp h
    exact hs ▸ congrArg₂ (fun m n ↦ mid m s₁ n) (hf hm) (hg hn)
  · exact False.elim (right_ne_mid _ _ _ _ h.symm)
  · exact False.elim (left_ne_right _ _ h.symm)
  · exact False.elim (right_ne_mid _ _ _ _ h)
  · exact congrArg right (hg (right_inj.mp h))

end Constructors

/-! ### 3. The Four-Branch Join Metric -/

section FourBranchMetric

variable {M : Type u} {N : Type v} [MetricSpace M] [MetricSpace N]

/-- The canonical four-branch join metric $D(p, q)$ on $M \star N$ evaluated using unit-bounded
truncations `Metric.unitBoundedDist` on $M$ and $N$. -/
def joinDist (p q : MetrizableJoin M N) : ℝ :=
  match p, q with
  | left m₁, left m₂ => unitBoundedDist m₁ m₂
  | left m₁, mid m₂ s₂ _ => min (unitBoundedDist m₁ m₂ + (1 - s₂.val)) (3 + s₂.val)
  | left _, right _ => 2
  | mid m₁ s₁ _, left m₂ => min (unitBoundedDist m₁ m₂ + (1 - s₁.val)) (3 + s₁.val)
  | right _, left _ => 2
  | right n₁, right n₂ => unitBoundedDist n₁ n₂
  | right n₁, mid _ s₂ n₂ => min ((s₂.val + 1) + unitBoundedDist n₁ n₂) (3 - s₂.val)
  | mid _ s₁ n₁, right n₂ => min ((s₁.val + 1) + unitBoundedDist n₁ n₂) (3 - s₁.val)
  | mid m₁ s₁ n₁, mid m₂ s₂ n₂ =>
      min (min (unitBoundedDist m₁ m₂ + |s₁.val - s₂.val| + unitBoundedDist n₁ n₂)
          (unitBoundedDist m₁ m₂ + (1 - s₁.val) + (1 - s₂.val)))
        (min ((s₁.val + 1) + (s₂.val + 1) + unitBoundedDist n₁ n₂) (4 - |s₁.val - s₂.val|))

@[simp] lemma joinDist_left_left (m₁ m₂ : M) :
    joinDist (left m₁ : MetrizableJoin M N) (left m₂) = unitBoundedDist m₁ m₂ := by rfl

@[simp] lemma joinDist_right_right (n₁ n₂ : N) :
    joinDist (right n₁ : MetrizableJoin M N) (right n₂) = unitBoundedDist n₁ n₂ := by rfl

@[simp] lemma joinDist_left_right (m : M) (n : N) :
    joinDist (left m : MetrizableJoin M N) (right n) = 2 := by rfl

@[simp] lemma joinDist_right_left (n : N) (m : M) :
    joinDist (right n : MetrizableJoin M N) (left m) = 2 := by rfl

@[simp] lemma joinDist_self (p : MetrizableJoin M N) : joinDist p p = 0 := by
  rcases p with m | ⟨m, s, n⟩ | n <;>
    simp only [joinDist, unitBoundedDist_self, sub_self, abs_zero, add_zero, zero_add]
  have h1 : 0 ≤ 1 - s.val + (1 - s.val) := by linarith [s.property.2]
  have h2 : 0 ≤ s.val + 1 + (s.val + 1) := by linarith [s.property.1]
  rw [min_eq_left h1, min_eq_left (le_min h2 (by norm_num))]

lemma joinDist_comm (p q : MetrizableJoin M N) : joinDist p q = joinDist q p := by
  rcases p with m₁ | ⟨m₁, s₁, n₁⟩ | n₁ <;> rcases q with m₂ | ⟨m₂, s₂, n₂⟩ | n₂ <;>
    simp only [joinDist, unitBoundedDist_comm, abs_sub_comm]
  congr 1
  · congr 1
    rw [add_assoc, add_comm (1 - s₁.val) (1 - s₂.val), ← add_assoc]
  · rw [add_comm (s₁.val + 1) (s₂.val + 1)]

lemma joinDist_le_three (p q : MetrizableJoin M N) : joinDist p q ≤ 3 := by
  rcases p with m₁ | ⟨m₁, s₁, n₁⟩ | n₁ <;> rcases q with m₂ | ⟨m₂, s₂, n₂⟩ | n₂ <;>
    simp only [joinDist]
  · exact (unitBoundedDist_le_one _ _).trans (by norm_num)
  · exact (min_le_left _ _).trans (by linarith [unitBoundedDist_le_one m₁ m₂, s₂.property.1])
  · norm_num
  · exact (min_le_left _ _).trans (by linarith [unitBoundedDist_le_one m₁ m₂, s₁.property.1])
  · have hA : unitBoundedDist m₁ m₂ + |s₁.val - s₂.val| + unitBoundedDist n₁ n₂ ≤
    2 + |s₁.val - s₂.val| := by
      linarith [unitBoundedDist_le_one m₁ m₂, unitBoundedDist_le_one n₁ n₂]
    have h1 : min (min (unitBoundedDist m₁ m₂ + |s₁.val - s₂.val| + unitBoundedDist n₁ n₂)
        (unitBoundedDist m₁ m₂ + (1 - s₁.val) + (1 - s₂.val)))
        (min (s₁.val + 1 + (s₂.val + 1) + unitBoundedDist n₁ n₂) (4 - |s₁.val - s₂.val|)) ≤
        unitBoundedDist m₁ m₂ + |s₁.val - s₂.val| + unitBoundedDist n₁ n₂ :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h2 : min (min (unitBoundedDist m₁ m₂ + |s₁.val - s₂.val| + unitBoundedDist n₁ n₂)
        (unitBoundedDist m₁ m₂ + (1 - s₁.val) + (1 - s₂.val)))
        (min (s₁.val + 1 + (s₂.val + 1) + unitBoundedDist n₁ n₂) (4 - |s₁.val - s₂.val|)) ≤
        4 - |s₁.val - s₂.val| :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · exact (min_le_left _ _).trans (by linarith [unitBoundedDist_le_one n₁ n₂, s₁.property.2])
  · norm_num
  · exact (min_le_left _ _).trans (by linarith [unitBoundedDist_le_one n₁ n₂, s₂.property.2])
  · exact (unitBoundedDist_le_one _ _).trans (by norm_num)

lemma eq_of_joinDist_eq_zero {p q : MetrizableJoin M N} (h : joinDist p q = 0) : p = q := by
  rcases p with m₁ | ⟨m₁, s₁, n₁⟩ | n₁ <;> rcases q with m₂ | ⟨m₂, s₂, n₂⟩ | n₂ <;>
    simp only [joinDist] at h
  · rw [unitBoundedDist_eq_zero.mp h]
  · rw [min_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact False.elim (by linarith [unitBoundedDist_nonneg m₁ m₂, s₂.property.2])
    · exact False.elim (by linarith [s₂.property.1])
  · norm_num at h
  · rw [min_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact False.elim (by linarith [unitBoundedDist_nonneg m₁ m₂, s₁.property.2])
    · exact False.elim (by linarith [s₁.property.1])
  · have hs₁ := s₁.property; have hs₂ := s₂.property
    have h4 : 0 < 4 - |s₁.val - s₂.val| := by
      have : |s₁.val - s₂.val| < 2 := abs_lt.mpr ⟨by linarith [hs₁.1, hs₂.2],
        by linarith [hs₁.2, hs₂.1]⟩
      linarith
    have hB : 0 < unitBoundedDist m₁ m₂ + (1 - s₁.val) + (1 - s₂.val) := by
      linarith [unitBoundedDist_nonneg m₁ m₂, hs₁.2, hs₂.2]
    have hC : 0 < s₁.val + 1 + (s₂.val + 1) + unitBoundedDist n₁ n₂ := by
      linarith [unitBoundedDist_nonneg n₁ n₂, hs₁.1, hs₂.1]
    have hA : unitBoundedDist m₁ m₂ + |s₁.val - s₂.val| + unitBoundedDist n₁ n₂ = 0 := by
      rw [min_eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [min_eq_iff] at h1
        exact h1.elim And.left fun ⟨hB0, _⟩ ↦ False.elim (hB.ne' hB0)
      · rw [min_eq_iff] at h2
        exact h2.elim (fun ⟨hC0, _⟩ ↦ False.elim (hC.ne' hC0))
          fun ⟨h40, _⟩ ↦ False.elim (h4.ne' h40)
    have hdn : unitBoundedDist n₁ n₂ = 0 := by
      linarith [unitBoundedDist_nonneg m₁ m₂, abs_nonneg (s₁.val -
        s₂.val), unitBoundedDist_nonneg n₁ n₂]
    have hdm : unitBoundedDist m₁ m₂ = 0 := by
      linarith [unitBoundedDist_nonneg m₁ m₂, abs_nonneg (s₁.val -
        s₂.val), unitBoundedDist_nonneg n₁ n₂]
    have hds : |s₁.val - s₂.val| = 0 := by
      linarith [unitBoundedDist_nonneg m₁ m₂, abs_nonneg (s₁.val -
        s₂.val), unitBoundedDist_nonneg n₁ n₂]
    rw [unitBoundedDist_eq_zero.mp hdm, unitBoundedDist_eq_zero.mp hdn,
      Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hds))]
  · rw [min_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact False.elim (by linarith [unitBoundedDist_nonneg n₁ n₂, s₁.property.1])
    · exact False.elim (by linarith [s₁.property.2])
  · norm_num at h
  · rw [min_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact False.elim (by linarith [unitBoundedDist_nonneg n₁ n₂, s₂.property.1])
    · exact False.elim (by linarith [s₂.property.2])
  · rw [unitBoundedDist_eq_zero.mp h]

private lemma branchVal_le_triple (p q : MetrizableJoin M N) (m₁ m₂ : M) (n₁ n₂ : N)
    (hpM : ∀ x, p = left x → x = m₁) (hpMid : ∀ x s y, p = mid x s y → x = m₁ ∧ y = n₁)
    (hqM : ∀ x, q = left x → x = m₂) (hqMid : ∀ x s y, q = mid x s y → x = m₂ ∧ y = n₂)
    (hpN : ∀ y, p = right y → y = n₁) (hqN : ∀ y, q = right y → y = n₂) :
    joinDist p q ≤ unitBoundedDist m₁ m₂ + |p.coord - q.coord| + unitBoundedDist n₁ n₂ ∧
    joinDist p q ≤ unitBoundedDist m₁ m₂ + (1 - p.coord) + (1 - q.coord) ∧
    joinDist p q ≤ (p.coord + 1) + (q.coord + 1) + unitBoundedDist n₁ n₂ ∧
    joinDist p q ≤ (1 - p.coord) + 2 + (q.coord + 1) ∧
    joinDist p q ≤ (p.coord + 1) + 2 + (1 - q.coord) := by
  have hm0 := unitBoundedDist_nonneg m₁ m₂
  have hm1 := unitBoundedDist_le_one m₁ m₂
  have hn0 := unitBoundedDist_nonneg n₁ n₂
  have hn1 := unitBoundedDist_le_one n₁ n₂
  rcases p with m₁' | ⟨m₁', s₁, n₁'⟩ | n₁' <;> rcases q with m₂' | ⟨m₂', s₂, n₂'⟩ | n₂'
  · rcases hpM m₁' rfl with rfl; rcases hqM m₂' rfl with rfl
    simp only [joinDist, coord_left, sub_self, abs_zero]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rcases hpM m₁' rfl with rfl; rcases hqMid m₂' s₂ n₂' rfl with ⟨rfl, rfl⟩
    have hs := s₂.property
    simp only [joinDist, coord_left, coord_mid, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s₂.val)]
    refine ⟨(min_le_left _ _).trans (by linarith), (min_le_left _ _).trans (by linarith),
      (min_le_right _ _).trans (by linarith), (min_le_right _ _).trans (by linarith),
      (min_le_right _ _).trans (by linarith [hs.2])⟩
  · simp only [joinDist, coord_left, coord_right, show |(1 : ℝ) - (-1)| = 2 by norm_num]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rcases hpMid m₁' s₁ n₁' rfl with ⟨rfl, rfl⟩; rcases hqM m₂' rfl with rfl
    have hs := s₁.property
    simp only [joinDist, coord_mid, coord_left, abs_of_nonpos (by linarith [hs.2] : s₁.val - 1 ≤ 0)]
    refine ⟨(min_le_left _ _).trans (by linarith), (min_le_left _ _).trans (by linarith),
      (min_le_right _ _).trans (by linarith), (min_le_right _ _).trans (by linarith [hs.2]),
      (min_le_right _ _).trans (by linarith)⟩
  · rcases hpMid m₁' s₁ n₁' rfl with ⟨rfl, rfl⟩; rcases hqMid m₂' s₂ n₂' rfl with ⟨rfl, rfl⟩
    simp only [joinDist, coord_mid]
    refine ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
    · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rcases le_total s₁.val s₂.val with h | h <;>
        [rw [abs_of_nonpos (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;> linarith
    · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rcases le_total s₁.val s₂.val with h | h <;>
        [rw [abs_of_nonpos (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;> linarith
  · rcases hpMid m₁' s₁ n₁' rfl with ⟨rfl, rfl⟩; rcases hqN n₂' rfl with rfl
    have hs := s₁.property
    simp only [joinDist, coord_mid, coord_right,
      abs_of_nonneg (by linarith [hs.1] : 0 ≤ s₁.val - (-1))]
    refine ⟨(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith),
      (min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith),
      (min_le_right _ _).trans (by linarith [hs.1])⟩
  · simp only [joinDist, coord_right, coord_left, show |(-1 : ℝ) - 1| = 2 by norm_num]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rcases hpN n₁' rfl with rfl; rcases hqMid m₂' s₂ n₂' rfl with ⟨rfl, rfl⟩
    have hs := s₂.property
    simp only [joinDist, coord_right, coord_mid,
      abs_of_nonpos (by linarith [hs.1] : -1 - s₂.val ≤ 0)]
    refine ⟨(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith),
      (min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith [hs.1]),
      (min_le_right _ _).trans (by linarith)⟩
  · rcases hpN n₁' rfl with rfl; rcases hqN n₂' rfl with rfl
    simp only [joinDist, coord_right, sub_self, abs_zero]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma branchVal_eval_ge (p q : MetrizableJoin M N) (m₁ m₂ : M) (n₁ n₂ : N)
    (hpM : ∀ x, p = left x → x = m₁) (hpMid : ∀ x s y, p = mid x s y → x = m₁ ∧ y = n₁)
    (hqM : ∀ x, q = left x → x = m₂) (hqMid : ∀ x s y, q = mid x s y → x = m₂ ∧ y = n₂)
    (hpN : ∀ y, p = right y → y = n₁) (hqN : ∀ y, q = right y → y = n₂) :
    (joinDist p q = unitBoundedDist m₁ m₂ + |p.coord - q.coord| + unitBoundedDist n₁ n₂) ∨
    (joinDist p q = unitBoundedDist m₁ m₂ + (1 - p.coord) + (1 - q.coord)) ∨
    (joinDist p q = (p.coord + 1) + (q.coord + 1) + unitBoundedDist n₁ n₂) ∨
    (joinDist p q = (1 - p.coord) + 2 + (q.coord + 1)) ∨
    (joinDist p q = (p.coord + 1) + 2 + (1 - q.coord)) := by
  rcases p with m₁' | ⟨m₁', s₁, n₁'⟩ | n₁' <;> rcases q with m₂' | ⟨m₂', s₂, n₂'⟩ | n₂'
  · rcases hpM m₁' rfl with rfl; rcases hqM m₂' rfl with rfl
    right; left; simp [joinDist]
  · rcases hpM m₁' rfl with rfl; rcases hqMid m₂' s₂ n₂' rfl with ⟨rfl, rfl⟩
    rcases min_choice (unitBoundedDist m₁' m₂' + (1 - s₂.val)) (3 + s₂.val) with h | h
    · right; left; simp only [joinDist, coord_left, coord_mid]; linarith
    · right; right; right; left; simp only [joinDist, coord_left, coord_mid]; linarith
  · right; right; right; left; simp [joinDist]
  · rcases hpMid m₁' s₁ n₁' rfl with ⟨rfl, rfl⟩; rcases hqM m₂' rfl with rfl
    rcases min_choice (unitBoundedDist m₁' m₂' + (1 - s₁.val)) (3 + s₁.val) with h | h
    · right; left; simp only [joinDist, coord_mid, coord_left]; linarith
    · right; right; right; right; simp only [joinDist, coord_mid, coord_left]; linarith
  · rcases hpMid m₁' s₁ n₁' rfl with ⟨rfl, rfl⟩; rcases hqMid m₂' s₂ n₂' rfl with ⟨rfl, rfl⟩
    simp only [joinDist, coord_mid]
    rcases min_choice (min (unitBoundedDist m₁' m₂' + |s₁.val - s₂.val| + unitBoundedDist n₁' n₂')
        (unitBoundedDist m₁' m₂' + (1 - s₁.val) + (1 - s₂.val)))
        (min ((s₁.val + 1) + (s₂.val + 1) +
          unitBoundedDist n₁' n₂') (4 - |s₁.val - s₂.val|)) with h | h
    · rcases min_choice (unitBoundedDist m₁' m₂' + |s₁.val - s₂.val| + unitBoundedDist n₁' n₂')
          (unitBoundedDist m₁' m₂' + (1 - s₁.val) + (1 - s₂.val)) with h1 | h1
      · left; exact h.trans h1
      · right; left; exact h.trans h1
    · rcases min_choice ((s₁.val + 1) + (s₂.val + 1) +
      unitBoundedDist n₁' n₂') (4 - |s₁.val - s₂.val|)
          with h2 | h2
      · right; right; left; exact h.trans h2
      · rcases le_total s₁.val s₂.val with hs | hs
        · right; right; right; right
          rw [h.trans h2, abs_of_nonpos (sub_nonpos.mpr hs)]; ring
        · right; right; right; left
          rw [h.trans h2, abs_of_nonneg (sub_nonneg.mpr hs)]; ring
  · rcases hpMid m₁' s₁ n₁' rfl with ⟨rfl, rfl⟩; rcases hqN n₂' rfl with rfl
    rcases min_choice ((s₁.val + 1) + unitBoundedDist n₁' n₂') (3 - s₁.val) with h | h
    · right; right; left; simp only [joinDist, coord_mid, coord_right]; linarith
    · right; right; right; left; simp only [joinDist, coord_mid, coord_right]; linarith
  · right; right; right; right; simp [joinDist]
  · rcases hpN n₁' rfl with rfl; rcases hqMid m₂' s₂ n₂' rfl with ⟨rfl, rfl⟩
    rcases min_choice ((s₂.val + 1) + unitBoundedDist n₁' n₂') (3 - s₂.val) with h | h
    · right; right; left; simp only [joinDist, coord_right, coord_mid]; linarith
    · right; right; right; right; simp only [joinDist, coord_right, coord_mid]; linarith
  · rcases hpN n₁' rfl with rfl; rcases hqN n₂' rfl with rfl
    right; right; left; simp [joinDist]

private lemma joinDist_triangle_with_rep (p₁ p₂ p₃ : MetrizableJoin M N)
    (m₁ m₂ m₃ : M) (n₁ n₂ n₃ : N)
    (hp₁M : ∀ x, p₁ = left x → x = m₁) (hp₁Mid : ∀ x s y, p₁ = mid x s y → x = m₁ ∧ y = n₁)
    (hp₁N : ∀ y, p₁ = right y → y = n₁)
    (hp₂M : ∀ x, p₂ = left x → x = m₂) (hp₂Mid : ∀ x s y, p₂ = mid x s y → x = m₂ ∧ y = n₂)
    (hp₂N : ∀ y, p₂ = right y → y = n₂)
    (hp₃M : ∀ x, p₃ = left x → x = m₃) (hp₃Mid : ∀ x s y, p₃ = mid x s y → x = m₃ ∧ y = n₃)
    (hp₃N : ∀ y, p₃ = right y → y = n₃) :
    joinDist p₁ p₃ ≤ joinDist p₁ p₂ + joinDist p₂ p₃ := by
  obtain ⟨hA, hB, hC, hE₁, hE₂⟩ :=
    branchVal_le_triple p₁ p₃ m₁ m₃ n₁ n₃ hp₁M hp₁Mid hp₃M hp₃Mid hp₁N hp₃N
  have hs₁ := p₁.neg_one_le_coord; have hs₁' := p₁.coord_le_one
  have hs₂ := p₂.neg_one_le_coord; have hs₂' := p₂.coord_le_one
  have hs₃ := p₃.neg_one_le_coord; have hs₃' := p₃.coord_le_one
  have hm := unitBoundedDist_triangle m₁ m₂ m₃
  have hn := unitBoundedDist_triangle n₁ n₂ n₃
  have hm13 := unitBoundedDist_le_one m₁ m₃
  have hn13 := unitBoundedDist_le_one n₁ n₃
  have hs_tri : |p₁.coord - p₃.coord| ≤ |p₁.coord - p₂.coord| + |p₂.coord - p₃.coord| :=
    abs_sub_le _ _ _
  have habs_l₁ : 1 - p₁.coord ≤ |p₁.coord - p₂.coord| + (1 - p₂.coord) := by
    linarith [le_abs_self (p₂.coord - p₁.coord), abs_sub_comm p₁.coord p₂.coord]
  have habs_l₂ : 1 - p₃.coord ≤ (1 - p₂.coord) + |p₂.coord - p₃.coord| := by
    linarith [le_abs_self (p₂.coord - p₃.coord)]
  have habs_r₁ : p₁.coord + 1 ≤ |p₁.coord - p₂.coord| + (p₂.coord + 1) := by
    linarith [le_abs_self (p₁.coord - p₂.coord)]
  have habs_r₂ : p₃.coord + 1 ≤ (p₂.coord + 1) + |p₂.coord - p₃.coord| := by
    linarith [le_abs_self (p₃.coord - p₂.coord), abs_sub_comm p₂.coord p₃.coord]
  rcases branchVal_eval_ge p₁ p₂ m₁ m₂ n₁ n₂ hp₁M hp₁Mid hp₂M hp₂Mid hp₁N hp₂N with
      h12 | h12 | h12 | h12 | h12 <;>
    rcases branchVal_eval_ge p₂ p₃ m₂ m₃ n₂ n₃ hp₂M hp₂Mid hp₃M hp₃Mid hp₂N hp₃N with
      h23 | h23 | h23 | h23 | h23
  all_goals
    linarith [hA, hB, hC, hE₁, hE₂, hm, hn, hm13, hn13, hs_tri, habs_l₁, habs_l₂, habs_r₁,
      habs_r₂, unitBoundedDist_nonneg m₁ m₂, unitBoundedDist_nonneg m₂ m₃,
        unitBoundedDist_nonneg n₁ n₂,
      unitBoundedDist_nonneg n₂ n₃, abs_nonneg (p₁.coord - p₂.coord),
      abs_nonneg (p₂.coord - p₃.coord)]

omit [MetricSpace M] [MetricSpace N] in
private lemma exists_join_rep (m₀ : M) (n₀ : N) (p : MetrizableJoin M N) :
    ∃ (m : M) (n : N), (∀ x, p = left x → x = m) ∧
      (∀ x s y, p = mid x s y → x = m ∧ y = n) ∧ (∀ y, p = right y → y = n) := by
  cases p with
  | left m =>
    exact ⟨m, n₀, fun _ h ↦ (left_inj.mp h).symm,
      fun _ _ _ h ↦ False.elim (left_ne_mid _ _ _ _ h),
      fun _ h ↦ False.elim (left_ne_right _ _ h)⟩
  | mid m s n =>
    exact ⟨m, n, fun _ h ↦ False.elim (left_ne_mid _ _ _ _ h.symm),
      fun _ _ _ h ↦ let ⟨hm, _, hn⟩ := mid_inj.mp h; ⟨hm.symm, hn.symm⟩,
      fun _ h ↦ False.elim (right_ne_mid _ _ _ _ h.symm)⟩
  | right n =>
    exact ⟨m₀, n, fun _ h ↦ False.elim (left_ne_right _ _ h.symm),
      fun _ _ _ h ↦ False.elim (right_ne_mid _ _ _ _ h),
      fun _ h ↦ (right_inj.mp h).symm⟩

lemma joinDist_triangle (p₁ p₂ p₃ : MetrizableJoin M N) :
    joinDist p₁ p₃ ≤ joinDist p₁ p₂ + joinDist p₂ p₃ := by
  by_cases hM : IsEmpty M
  · rcases p₁ with m₁ | ⟨m₁, _, _⟩ | n₁
    · exact isEmptyElim m₁
    · exact isEmptyElim m₁
    · rcases p₂ with m₂ | ⟨m₂, _, _⟩ | n₂
      · exact isEmptyElim m₂
      · exact isEmptyElim m₂
      · rcases p₃ with m₃ | ⟨m₃, _, _⟩ | n₃
        · exact isEmptyElim m₃
        · exact isEmptyElim m₃
        · exact unitBoundedDist_triangle n₁ n₂ n₃
  by_cases hN : IsEmpty N
  · rcases p₁ with m₁ | ⟨m₁, _, n₁⟩ | n₁
    · rcases p₂ with m₂ | ⟨m₂, _, n₂⟩ | n₂
      · rcases p₃ with m₃ | ⟨m₃, _, n₃⟩ | n₃
        · exact unitBoundedDist_triangle m₁ m₂ m₃
        · exact isEmptyElim n₃
        · exact isEmptyElim n₃
      · exact isEmptyElim n₂
      · exact isEmptyElim n₂
    · exact isEmptyElim n₁
    · exact isEmptyElim n₁
  obtain ⟨m₀⟩ := not_isEmpty_iff.mp hM
  obtain ⟨n₀⟩ := not_isEmpty_iff.mp hN
  obtain ⟨m₁, n₁, h1M, h1Mid, h1N⟩ := exists_join_rep m₀ n₀ p₁
  obtain ⟨m₂, n₂, h2M, h2Mid, h2N⟩ := exists_join_rep m₀ n₀ p₂
  obtain ⟨m₃, n₃, h3M, h3Mid, h3N⟩ := exists_join_rep m₀ n₀ p₃
  exact joinDist_triangle_with_rep p₁ p₂ p₃ m₁ m₂ m₃ n₁ n₂ n₃
    h1M h1Mid h1N h2M h2Mid h2N h3M h3Mid h3N

/-- The canonical metric space structure on `MetrizableJoin M N` induced by `joinDist` for
compatible metric spaces `M` and `N`. -/
@[instance_reducible]
noncomputable def joinMetricSpace : MetricSpace (MetrizableJoin M N) where
  dist := joinDist
  dist_self := joinDist_self
  dist_comm := joinDist_comm
  dist_triangle := joinDist_triangle
  eq_of_dist_eq_zero := eq_of_joinDist_eq_zero

lemma joinMetricSpace_dist_eq (p q : MetrizableJoin M N) :
    @dist (MetrizableJoin M N) joinMetricSpace.toDist p q = joinDist p q := by rfl

lemma joinDist_nonneg (p q : MetrizableJoin M N) : 0 ≤ joinDist p q :=
  @dist_nonneg _ joinMetricSpace.toPseudoMetricSpace p q

end FourBranchMetric

/-! ### 4. Sequence-Convergence Characterizations in the Join Metric -/

section MetricConvergence

variable {M : Type u} {N : Type v} [MetricSpace M] [MetricSpace N]

private lemma joinDist_left_eq_of_coord_pos {m : M} {p : MetrizableJoin M N} (hp : 0 < p.coord) :
    joinDist (left m) p = unitBoundedDist m (p.leftProj m) + (1 - p.coord) := by
  rcases p with m' | ⟨m', s, n⟩ | n
  · simp [joinDist]
  · rw [coord_mid] at hp
    simp only [joinDist, coord_mid, leftProj_mid]
    have hm1 : unitBoundedDist m m' ≤ 1 := unitBoundedDist_le_one m m'
    refine min_eq_left ?_
    linarith
  · exfalso; rw [coord_right] at hp; linarith

private lemma joinDist_right_eq_of_coord_neg {n : N} {p : MetrizableJoin M N} (hp : p.coord < 0) :
    joinDist (right n) p = (p.coord + 1) + unitBoundedDist n (p.rightProj n) := by
  rcases p with m | ⟨m, s, n'⟩ | n'
  · exfalso; rw [coord_left] at hp; linarith
  · rw [coord_mid] at hp
    simp only [joinDist, coord_mid, rightProj_mid]
    have hn1 : unitBoundedDist n n' ≤ 1 := unitBoundedDist_le_one n n'
    refine min_eq_left ?_
    linarith
  · simp [joinDist]

/-- Sequence convergence to `left m` in the four-branch join metric. -/
theorem tendsto_joinMetric_left_iff {u : ℕ → MetrizableJoin M N} {m : M} :
    Tendsto (fun k ↦ joinDist (left m : MetrizableJoin M N) (u k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ (u k).coord) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (u k).leftProj m) atTop (𝓝 m) := by
  constructor
  · intro h
    have hlt : ∀ᶠ k in atTop, joinDist (left m : MetrizableJoin M N) (u k) < 1 :=
      (Metric.tendsto_nhds.mp h 1 one_pos).mono fun k hk ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (joinDist_nonneg _ _)] using hk
    have hgt0 : ∀ᶠ k in atTop, (0 : ℝ) < (u k).coord := hlt.mono fun k hk ↦ by
      rcases hu : u k with m' | ⟨m', s, n⟩ | n
      · rw [coord_left]; norm_num
      · rw [hu] at hk
        simp only [joinDist] at hk
        rw [coord_mid]
        rcases min_lt_iff.mp hk with hk1 | hk2
        · linarith [unitBoundedDist_nonneg m m']
        · linarith [s.property.1]
      · rw [hu] at hk
        simp only [joinDist] at hk; norm_num at hk
    have hdecomp : ∀ᶠ k in atTop,
        joinDist (left m) (u k) = unitBoundedDist m ((u k).leftProj m) + (1 - (u k).coord) :=
      hgt0.mono fun k hk ↦ joinDist_left_eq_of_coord_pos hk
    have h1s : Tendsto (fun k ↦ 1 - (u k).coord) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun k ↦ by linarith [(u k).coord_le_one]) ?_ h
      exact hdecomp.mono fun k hEq ↦ by linarith [unitBoundedDist_nonneg m ((u k).leftProj m)]
    have hcoord : Tendsto (fun k ↦ (u k).coord) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1s
    have hbdm : Tendsto (fun k ↦ unitBoundedDist m ((u k).leftProj m)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ unitBoundedDist_nonneg _ _) ?_ h
      exact hdecomp.mono fun k hEq ↦ by linarith [(u k).coord_le_one]
    exact ⟨hcoord, tendsto_unitBoundedDist_zero_iff.mp hbdm⟩
  · rintro ⟨hcoord, hm⟩
    have hgt : ∀ᶠ k in atTop, (0 : ℝ) < (u k).coord := hcoord (Ioi_mem_nhds zero_lt_one)
    have hbdm := tendsto_unitBoundedDist_zero_iff.mpr hm
    have h1s : Tendsto (fun k ↦ 1 - (u k).coord) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcoord
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ joinDist_nonneg _ _) ?_
      (by simpa using hbdm.add h1s)
    exact hgt.mono fun k hk ↦ le_of_eq (joinDist_left_eq_of_coord_pos (m := m) hk)

/-- Sequence convergence to `right n` in the four-branch join metric. -/
theorem tendsto_joinMetric_right_iff {u : ℕ → MetrizableJoin M N} {n : N} :
    Tendsto (fun k ↦ joinDist (right n : MetrizableJoin M N) (u k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ (u k).coord) atTop (𝓝 (-1)) ∧
      Tendsto (fun k ↦ (u k).rightProj n) atTop (𝓝 n) := by
  constructor
  · intro h
    have hlt : ∀ᶠ k in atTop, joinDist (right n : MetrizableJoin M N) (u k) < 1 :=
      (Metric.tendsto_nhds.mp h 1 one_pos).mono fun k hk ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (joinDist_nonneg _ _)] using hk
    have hlt0 : ∀ᶠ k in atTop, (u k).coord < 0 := hlt.mono fun k hk ↦ by
      rcases hu : u k with m | ⟨m, s, n'⟩ | n'
      · rw [hu] at hk
        simp only [joinDist] at hk; norm_num at hk
      · rw [hu] at hk
        simp only [joinDist] at hk
        rw [coord_mid]
        rcases min_lt_iff.mp hk with hk1 | hk2
        · linarith [unitBoundedDist_nonneg n n']
        · linarith [s.property.2]
      · rw [coord_right]; norm_num
    have hdecomp : ∀ᶠ k in atTop,
        joinDist (right n) (u k) = ((u k).coord + 1) + unitBoundedDist n ((u k).rightProj n) :=
      hlt0.mono fun k hk ↦ joinDist_right_eq_of_coord_neg hk
    have h1s : Tendsto (fun k ↦ (u k).coord + 1) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun k ↦ by linarith [(u k).neg_one_le_coord]) ?_ h
      exact hdecomp.mono fun k hEq ↦ by linarith [unitBoundedDist_nonneg n ((u k).rightProj n)]
    have hcoord : Tendsto (fun k ↦ (u k).coord) atTop (𝓝 (-1)) := by
      simpa using h1s.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hbdn : Tendsto (fun k ↦ unitBoundedDist n ((u k).rightProj n)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ unitBoundedDist_nonneg _ _) ?_ h
      exact hdecomp.mono fun k hEq ↦ by linarith [(u k).neg_one_le_coord]
    exact ⟨hcoord, tendsto_unitBoundedDist_zero_iff.mp hbdn⟩
  · rintro ⟨hcoord, hn⟩
    have hlt : ∀ᶠ k in atTop, (u k).coord < 0 :=
      hcoord (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    have hbdn := tendsto_unitBoundedDist_zero_iff.mpr hn
    have h1s : Tendsto (fun k ↦ (u k).coord + 1) atTop (𝓝 0) := by
      simpa using hcoord.add (tendsto_const_nhds (x := (1 : ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ joinDist_nonneg _ _) ?_
      (by simpa using h1s.add hbdn)
    exact hlt.mono fun k hk ↦ le_of_eq (joinDist_right_eq_of_coord_neg (n := n) hk)

/-- Sequence convergence to an interior point `mid m s n` in the four-branch join metric. -/
theorem tendsto_joinMetric_mid_iff {u : ℕ → MetrizableJoin M N} {m : M}
    {s : Ioo (-1 : ℝ) 1} {n : N} :
    Tendsto (fun k ↦ joinDist (mid m s n : MetrizableJoin M N) (u k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ (u k).coord) atTop (𝓝 s.val) ∧
      Tendsto (fun k ↦ (u k).leftProj m) atTop (𝓝 m) ∧
      Tendsto (fun k ↦ (u k).rightProj n) atTop (𝓝 n) := by
  let η : ℝ := min (1 - s.val) (s.val + 1)
  have hη : 0 < η := lt_min (by linarith [s.property.2]) (by linarith [s.property.1])
  constructor
  · intro h
    have hsmall : ∀ᶠ k in atTop, joinDist (mid m s n) (u k) < min (η / 3) 1 :=
      (Metric.tendsto_nhds.mp h (min (η / 3) 1) (lt_min (by linarith) one_pos)).mono fun k hk ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (joinDist_nonneg _ _)] using hk
    have hmid : ∀ᶠ k in atTop, ∃ m' s' n', u k = mid m' s' n' ∧
        unitBoundedDist m m' + |s.val - s'.val| + unitBoundedDist n n' < η / 3 := by
      refine hsmall.mono fun k hk ↦ ?_
      have hk_third : joinDist (mid m s n) (u k) < η / 3 := lt_of_lt_of_le hk (min_le_left _ _)
      have h1s : η ≤ 1 - s.val := min_le_left _ _
      have hs1 : η ≤ s.val + 1 := min_le_right _ _
      have hη1 : η ≤ 1 := by linarith
      rcases hu : u k with m' | ⟨m', s', n'⟩ | n'
      · rw [hu] at hk_third
        simp only [joinDist] at hk_third
        rcases min_lt_iff.mp hk_third with hkA | hkB
        · exfalso; linarith [unitBoundedDist_nonneg m m']
        · exfalso; linarith [s.property.1]
      · refine ⟨m', s', n', rfl, ?_⟩
        rw [hu] at hk_third
        simp only [joinDist] at hk_third
        rcases min_lt_iff.mp hk_third with hkL | hkR
        · rcases min_lt_iff.mp hkL with hkA | hkB
          · exact hkA
          · exfalso; linarith [unitBoundedDist_nonneg m m', s'.property.2]
        · rcases min_lt_iff.mp hkR with hkC | hkE
          · exfalso; linarith [unitBoundedDist_nonneg n n', s'.property.1]
          · exfalso
            have hlt2 : |s.val - s'.val| < 2 :=
              abs_lt.mpr ⟨by linarith [s.property.1, s'.property.2], by linarith [s.property.2,
                s'.property.1]⟩
            linarith
      · rw [hu] at hk_third
        simp only [joinDist] at hk_third
        rcases min_lt_iff.mp hk_third with hkA | hkB
        · exfalso; linarith [unitBoundedDist_nonneg n n']
        · exfalso; linarith [s.property.2]
    have hEq_dist : ∀ᶠ k in atTop, ∃ m' s' n', u k = mid m' s' n' ∧
        joinDist (mid m s n) (u k) =
          unitBoundedDist m m' + |s.val - s'.val| + unitBoundedDist n n' := by
      refine hmid.mono fun k ⟨m', s', n', hu, hA_lt⟩ ↦ ⟨m', s', n', hu, ?_⟩
      rw [hu]
      simp only [joinDist]
      have h1s : η ≤ 1 - s.val := min_le_left _ _
      have hs1 : η ≤ s.val + 1 := min_le_right _ _
      have hη1 : η ≤ 1 := by linarith
      have hss' : |s.val - s'.val| < η / 3 := by
        linarith [unitBoundedDist_nonneg m m', unitBoundedDist_nonneg n n']
      have hs_lo : -(η / 3) < s.val - s'.val := (abs_lt.mp hss').1
      have hs_hi : s.val - s'.val < η / 3 := (abs_lt.mp hss').2
      have hB_ge : unitBoundedDist m m' + |s.val - s'.val| + unitBoundedDist n n' ≤
          unitBoundedDist m m' + (1 - s.val) + (1 - s'.val) := by
        linarith [unitBoundedDist_nonneg m m']
      have hC_ge : unitBoundedDist m m' + |s.val - s'.val| + unitBoundedDist n n' ≤
          (s.val + 1) + (s'.val + 1) + unitBoundedDist n n' := by
        linarith [unitBoundedDist_nonneg n n']
      have hE_ge : unitBoundedDist m m' + |s.val - s'.val| + unitBoundedDist n n' ≤
        4 - |s.val - s'.val| := by
        linarith [unitBoundedDist_le_one m m', unitBoundedDist_le_one n n']
      rw [min_eq_left hB_ge, min_eq_left (le_min hC_ge hE_ge)]
    have hcoord_abs : Tendsto (fun k ↦ |s.val - (u k).coord|) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h
      refine hEq_dist.mono fun k ⟨m', s', n', hu, hEq⟩ ↦ ?_
      rw [hEq, hu, coord_mid]
      linarith [unitBoundedDist_nonneg m m', unitBoundedDist_nonneg n n']
    have hcoord : Tendsto (fun k ↦ (u k).coord) atTop (𝓝 s.val) := by
      rw [Metric.tendsto_nhds] at hcoord_abs ⊢
      intro ε hε
      filter_upwards [hcoord_abs ε hε] with k hk
      simpa [Real.dist_eq, abs_sub_comm] using hk
    have hbdm : Tendsto (fun k ↦ unitBoundedDist m ((u k).leftProj m)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ unitBoundedDist_nonneg _ _) ?_ h
      refine hEq_dist.mono fun k ⟨m', s', n', hu, hEq⟩ ↦ ?_
      rw [hEq, hu, leftProj_mid]
      linarith [abs_nonneg (s.val - s'.val), unitBoundedDist_nonneg n n']
    have hbdn : Tendsto (fun k ↦ unitBoundedDist n ((u k).rightProj n)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ unitBoundedDist_nonneg _ _) ?_ h
      refine hEq_dist.mono fun k ⟨m', s', n', hu, hEq⟩ ↦ ?_
      rw [hEq, hu, rightProj_mid]
      linarith [abs_nonneg (s.val - s'.val), unitBoundedDist_nonneg m m']
    exact ⟨hcoord, tendsto_unitBoundedDist_zero_iff.mp hbdm,
      tendsto_unitBoundedDist_zero_iff.mp hbdn⟩
  · rintro ⟨hcoord, hm, hn⟩
    have hIoo : ∀ᶠ k in atTop, (u k).coord ∈ Ioo (-1 : ℝ) 1 :=
      hcoord (isOpen_Ioo.mem_nhds s.property)
    have hbdm := tendsto_unitBoundedDist_zero_iff.mpr hm
    have hbdn := tendsto_unitBoundedDist_zero_iff.mpr hn
    have hcs : Tendsto (fun k ↦ |s.val - (u k).coord|) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := s.val)).sub hcoord).abs
    have hsum : Tendsto (fun k ↦ unitBoundedDist m ((u k).leftProj m) +
        |s.val - (u k).coord| + unitBoundedDist n ((u k).rightProj n)) atTop (𝓝 0) := by
      simpa using (hbdm.add hcs).add hbdn
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ joinDist_nonneg _ _) ?_ hsum
    refine hIoo.mono fun k hk ↦ ?_
    rcases hu : u k with m' | ⟨m', s', n'⟩ | n'
    · exfalso; rw [hu, coord_left] at hk; linarith [hk.2]
    · simp only [joinDist, coord_mid, leftProj_mid, rightProj_mid]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · exfalso; rw [hu, coord_right] at hk; linarith [hk.1]

end MetricConvergence

end MetrizableJoin

end TopologicalSpace
