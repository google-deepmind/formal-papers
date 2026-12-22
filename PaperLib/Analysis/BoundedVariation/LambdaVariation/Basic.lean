module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.Basic

/-!
# Multidimensional Generalized and Partial $\Lambda$-Variation on $T^d$

This module defines the paper-independent theory of multidimensional $(\Lambda^1, \ldots,
\Lambda^d)$-variation, continuity in $\Lambda$-variation ($CV_\Lambda$), partial $\Lambda$-variation
($PBV_\Lambda$), and partial moduli of variation $v_i(n, f)$ on the $d$-dimensional torus cube
$T^d = [0, 2\pi]^d$ using canonical Mathlib types:

* `torusInterval`, `torusCube`, `IsCoordPeriodic`, `IsTorusFunction`, and `torusClass`.
* `IsTorusIntervalFamily` ($\Omega$ and $\Omega_n$) over endpoint maps `a b : Fin len → ℝ`.
* `cornerPoint` and `mixedDiff` $f(J^{j_1} \times \cdots \times J^{j_p}, x^{\widetilde{\alpha}})$,
  including the 1D and inductive recurrence formulas.
* `variationFiniteSum`, `sliceVariation`, `indexSetVariation`, `totalVariation`, `BVMulti`,
  `CVMulti`, `partialVariation`, `PBVMulti`, their isotropic specializations (`BVLambda`,
  `CVLambda`, `PBVLambda`, `BVH`, `CVH`, `PBVH`, `BVHardy`, `PBVHardy`), and
  `partialModulusOfVariation`.

## References

* Ushangi Goginava, Artur Sahakian, *On the convergence of multiple Fourier series of functions
  of bounded partial generalized variation*, arXiv:1210.4440 (2012) (source licensed under CC BY
  3.0).
-/

public section
noncomputable section

namespace LambdaVariation

open Set Filter Topology BigOperators Finset
open scoped ENNReal

/-- The base interval $T := [0, 2\pi]$. -/
def torusInterval : Set ℝ := Set.Icc 0 (2 * Real.pi)

theorem torusInterval_def : torusInterval = Set.Icc 0 (2 * Real.pi) := by rfl

@[simp]
theorem mem_torusInterval_iff {t : ℝ} :
    t ∈ torusInterval ↔ 0 ≤ t ∧ t ≤ 2 * Real.pi := by
  rfl

/-- The $d$-dimensional cube $T^d := [0, 2\pi]^d$. -/
def torusCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ torusInterval)

theorem torusCube_def (d : ℕ) :
    torusCube d = Set.pi Set.univ (fun _ ↦ torusInterval) := by rfl

@[simp]
theorem mem_torusCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ torusCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 2 * Real.pi := by
  simp only [torusCube, Set.mem_univ_pi, mem_torusInterval_iff]

theorem zero_mem_torusCube (d : ℕ) : (0 : Fin d → ℝ) ∈ torusCube d := by
  rw [mem_torusCube_iff]
  intro i
  exact ⟨le_rfl, by positivity⟩

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is $2\pi$-periodic in each coordinate. -/
def IsCoordPeriodic {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin d) (x : Fin d → ℝ),
    f (Function.update x i (x i + 2 * Real.pi)) = f x

theorem isCoordPeriodic_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    IsCoordPeriodic f ↔
      ∀ (i : Fin d) (x : Fin d → ℝ),
        f (Function.update x i (x i + 2 * Real.pi)) = f x := by
  rfl

/-- Standing regularity of a function on the $d$-torus: Borel measurable and coordinatewise
$2\pi$-periodic. -/
def IsTorusFunction {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  Measurable f ∧ IsCoordPeriodic f

@[simp]
theorem isTorusFunction_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    IsTorusFunction f ↔ Measurable f ∧ IsCoordPeriodic f := by
  rfl

/-- Restriction of a function class $V$ to measurable coordinatewise $2\pi$-periodic functions. -/
def torusClass {d : ℕ} (V : Set ((Fin d → ℝ) → ℝ)) : Set ((Fin d → ℝ) → ℝ) :=
  V ∩ {f | IsTorusFunction f}

theorem torusClass_def {d : ℕ} (V : Set ((Fin d → ℝ) → ℝ)) :
    torusClass V = V ∩ {f | IsTorusFunction f} := by rfl

@[simp]
theorem mem_torusClass_iff {d : ℕ} {V : Set ((Fin d → ℝ) → ℝ)}
    {f : (Fin d → ℝ) → ℝ} :
    f ∈ torusClass V ↔ f ∈ V ∧ IsTorusFunction f := by
  rfl

/-- Predicate expressing that `a b : Fin m → ℝ` define $m$ nondegenerate pairwise nonoverlapping
open subintervals $(a_k, b_k) \subset T = [0, 2\pi]$. -/
def IsTorusIntervalFamily (m : ℕ) (a b : Fin m → ℝ) : Prop :=
  (∀ k : Fin m, 0 ≤ a k ∧ a k < b k ∧ b k ≤ 2 * Real.pi) ∧
    Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))

@[simp]
theorem isTorusIntervalFamily_iff {m : ℕ} {a b : Fin m → ℝ} :
    IsTorusIntervalFamily m a b ↔
      (∀ k : Fin m, 0 ≤ a k ∧ a k < b k ∧ b k ≤ 2 * Real.pi) ∧
        Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) := by
  rfl

theorem isTorusIntervalFamily_zero (a b : Fin 0 → ℝ) :
    IsTorusIntervalFamily 0 a b :=
  ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩

theorem isTorusIntervalFamily_singleton {lo hi : ℝ}
    (h0 : 0 ≤ lo) (hlt : lo < hi) (hpi : hi ≤ 2 * Real.pi) :
    IsTorusIntervalFamily 1 (fun _ ↦ lo) (fun _ ↦ hi) :=
  ⟨fun _ ↦ ⟨h0, hlt, hpi⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- Corner evaluation point in $\mathbb{R}^d$ for base point $x$, active index set
$\alpha \subseteq \{1, \ldots, d\}$, upper-endpoint subset $\beta \subseteq \alpha$, and endpoint
maps `a b : Fin d → ℝ`. -/
def cornerPoint {d : ℕ} (α β : Finset (Fin d)) (a b x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ if i ∈ α then (if i ∈ β then b i else a i) else x i

@[simp]
theorem cornerPoint_apply_of_notMem {d : ℕ} {α β : Finset (Fin d)}
    {a b x : Fin d → ℝ} {i : Fin d} (hi : i ∉ α) :
    cornerPoint α β a b x i = x i := by
  simp [cornerPoint, hi]

@[simp]
theorem cornerPoint_apply_of_mem_of_mem {d : ℕ} {α β : Finset (Fin d)}
    {a b x : Fin d → ℝ} {i : Fin d} (hiα : i ∈ α) (hiβ : i ∈ β) :
    cornerPoint α β a b x i = b i := by
  simp [cornerPoint, hiα, hiβ]

@[simp]
theorem cornerPoint_apply_of_mem_of_notMem {d : ℕ} {α β : Finset (Fin d)}
    {a b x : Fin d → ℝ} {i : Fin d} (hiα : i ∈ α) (hiβ : i ∉ β) :
    cornerPoint α β a b x i = a i := by
  simp [cornerPoint, hiα, hiβ]

@[simp]
theorem cornerPoint_empty {d : ℕ} (β : Finset (Fin d)) (a b x : Fin d → ℝ) :
    cornerPoint ∅ β a b x = x := by
  ext i
  simp [cornerPoint]

theorem cornerPoint_mem_torusCube {d : ℕ} (α β : Finset (Fin d))
    {a b x : Fin d → ℝ} (ha : ∀ i ∈ α, a i ∈ torusInterval)
    (hb : ∀ i ∈ α, b i ∈ torusInterval) (hx : x ∈ torusCube d) :
    cornerPoint α β a b x ∈ torusCube d := by
  rw [mem_torusCube_iff] at hx ⊢
  intro i
  by_cases hiα : i ∈ α
  · by_cases hiβ : i ∈ β
    · simpa [cornerPoint, hiα, hiβ] using hb i hiα
    · simpa [cornerPoint, hiα, hiβ] using ha i hiα
  · simpa [cornerPoint, hiα] using hx i

/-- Mixed difference $f(J^{j_1} \times \cdots \times J^{j_p}, x^{\widetilde{\alpha}})$ over
coordinate subset $\alpha \subseteq \{1, \ldots, d\}$ for intervals $J^j = (a_j, b_j)$. -/
def mixedDiff {d : ℕ} (f : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) : ℝ :=
  ∑ β ∈ α.powerset, (-1 : ℝ) ^ (α.card - β.card) * f (cornerPoint α β a b x)

theorem mixedDiff_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) :
    mixedDiff f α a b x =
      ∑ β ∈ α.powerset, (-1 : ℝ) ^ (α.card - β.card) * f (cornerPoint α β a b x) := by
  rfl

@[simp]
theorem mixedDiff_empty {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a b x : Fin d → ℝ) :
    mixedDiff f ∅ a b x = f x := by
  simp [mixedDiff]

/-- Inductive recurrence for the mixed difference when inserting a coordinate $k \notin \alpha$. -/
theorem mixedDiff_insert {d : ℕ} (f : (Fin d → ℝ) → ℝ) {α : Finset (Fin d)}
    {k : Fin d} (hk : k ∉ α) (a b x : Fin d → ℝ) :
    mixedDiff f (insert k α) a b x =
      mixedDiff f α a b (Function.update x k (b k)) -
        mixedDiff f α a b (Function.update x k (a k)) := by
  rw [mixedDiff_def, Finset.powerset_insert, Finset.sum_union]
  · have h_left :
        ∑ β ∈ α.powerset, (-1 : ℝ) ^ ((insert k α).card - β.card) *
          f (cornerPoint (insert k α) β a b x) =
        -mixedDiff f α a b (Function.update x k (a k)) := by
      rw [mixedDiff_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [Finset.mem_powerset] at hβ
      have hkβ : k ∉ β := fun h ↦ hk (hβ h)
      have hcard : (insert k α).card - β.card = (α.card - β.card) + 1 := by
        rw [Finset.card_insert_of_notMem hk]
        have hle : β.card ≤ α.card := Finset.card_le_card hβ
        omega
      have hpt : cornerPoint (insert k α) β a b x =
          cornerPoint α β a b (Function.update x k (a k)) := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [cornerPoint, hk, hkβ]
        · by_cases hiα : i ∈ α
          · simp [cornerPoint, hik, hiα]
          · simp [cornerPoint, hik, hiα]
      rw [hcard, pow_succ, hpt]
      ring
    have h_right :
        ∑ β ∈ α.powerset.image (insert k),
          (-1 : ℝ) ^ ((insert k α).card - β.card) *
            f (cornerPoint (insert k α) β a b x) =
        mixedDiff f α a b (Function.update x k (b k)) := by
      rw [Finset.sum_image, mixedDiff_def]
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        rw [Finset.mem_powerset] at hβ
        have hkβ : k ∉ β := fun h ↦ hk (hβ h)
        have hcard : (insert k α).card - (insert k β).card = α.card - β.card := by
          rw [Finset.card_insert_of_notMem hk, Finset.card_insert_of_notMem hkβ]
          omega
        have hpt : cornerPoint (insert k α) (insert k β) a b x =
            cornerPoint α β a b (Function.update x k (b k)) := by
          ext i
          by_cases hik : i = k
          · subst hik; simp [cornerPoint, hk]
          · by_cases hiα : i ∈ α
            · simp [cornerPoint, hik, hiα]
            · simp [cornerPoint, hik, hiα]
        rw [hcard, hpt]
      · intro β₁ hβ₁ β₂ hβ₂ h_eq
        have hβ₁' : β₁ ⊆ α := Finset.mem_powerset.mp hβ₁
        have hβ₂' : β₂ ⊆ α := Finset.mem_powerset.mp hβ₂
        have hk₁ : k ∉ β₁ := fun h ↦ hk (hβ₁' h)
        have hk₂ : k ∉ β₂ := fun h ↦ hk (hβ₂' h)
        simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using
          congrArg (Finset.erase · k) h_eq
    rw [h_left, h_right]
    ring
  · rw [Finset.disjoint_left]
    intro β hβ₁ hβ₂
    rw [Finset.mem_powerset] at hβ₁
    rw [Finset.mem_image] at hβ₂
    rcases hβ₂ with ⟨γ, _, rfl⟩
    exact hk (hβ₁ (Finset.mem_insert_self k γ))

/-- For a single variable $\alpha = \{k\}$, the mixed difference is the 1D increment. -/
theorem mixedDiff_singleton {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d)
    (a b x : Fin d → ℝ) :
    mixedDiff f {k} a b x =
      f (Function.update x k (b k)) - f (Function.update x k (a k)) := by
  have h := mixedDiff_insert f (Finset.notMem_empty k) a b x
  simpa using h

/-- Expansion of the mixed difference over $\alpha$ into $2^{|\alpha| - 1}$ one-dimensional
differences along a chosen coordinate $k \in \alpha$. -/
theorem mixedDiff_eq_sum_singleton_erase {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    {α : Finset (Fin d)} {k : Fin d} (hk : k ∈ α) (a b x : Fin d → ℝ) :
    mixedDiff f α a b x =
      ∑ β ∈ (α.erase k).powerset,
        (-1 : ℝ) ^ ((α.erase k).card - β.card) *
          mixedDiff f {k} a b (cornerPoint (α.erase k) β a b x) := by
  have hα : insert k (α.erase k) = α := Finset.insert_erase hk
  conv_lhs => rw [← hα]
  rw [mixedDiff_insert f (Finset.notMem_erase k α) a b x, mixedDiff_def, mixedDiff_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [mixedDiff_singleton]
  have h_up_b :
      cornerPoint (α.erase k) β a b (Function.update x k (b k)) =
        Function.update (cornerPoint (α.erase k) β a b x) k (b k) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [cornerPoint]
    · simp [cornerPoint, hik]
  have h_up_a :
      cornerPoint (α.erase k) β a b (Function.update x k (a k)) =
        Function.update (cornerPoint (α.erase k) β a b x) k (a k) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [cornerPoint]
    · simp [cornerPoint, hik]
  rw [h_up_b, h_up_a, mul_sub]

/-- Triangle-inequality bound for the mixed difference expanded along $k \in \alpha$. -/
theorem abs_mixedDiff_le_sum_abs_singleton_erase {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    {α : Finset (Fin d)} {k : Fin d} (hk : k ∈ α) (a b x : Fin d → ℝ) :
    |mixedDiff f α a b x| ≤
      ∑ β ∈ (α.erase k).powerset,
        |mixedDiff f {k} a b (cornerPoint (α.erase k) β a b x)| := by
  rw [mixedDiff_eq_sum_singleton_erase f hk a b x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The multi-index set $\prod_{j \in \alpha} \{0, \ldots, m_j - 1\}$. -/
def boxIndexFinset {d : ℕ} (α : Finset (Fin d)) (m : Fin d → ℕ) :
    Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j : Fin d ↦
    if j ∈ α then Finset.range (m j) else {0}

@[simp]
theorem mem_boxIndexFinset_iff {d : ℕ} {α : Finset (Fin d)}
    {m : Fin d → ℕ} {g : Fin d → ℕ} :
    g ∈ boxIndexFinset α m ↔
      (∀ j ∈ α, g j < m j) ∧ (∀ j ∉ α, g j = 0) := by
  simp only [boxIndexFinset, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have := h j; simpa [hj] using this
    · have := h j; simpa [hj] using this
  · rintro ⟨h₁, h₂⟩ j
    by_cases hj : j ∈ α
    · simp [hj, h₁ j hj]
    · simp [hj, h₂ j hj]

/-- Endpoint vector selected by a multi-index `g : Fin d → ℕ` from coordinate endpoint
families `e : ∀ j : Fin d, Fin (m j) → ℝ` (defaulting to `0` out of bounds). -/
def selectEndpoint {d : ℕ} {m : Fin d → ℕ} (e : ∀ j : Fin d, Fin (m j) → ℝ)
    (g : Fin d → ℕ) : Fin d → ℝ :=
  fun j ↦ if h : g j < m j then e j ⟨g j, h⟩ else 0

@[simp]
theorem selectEndpoint_apply_of_lt {d : ℕ} {m : Fin d → ℕ}
    (e : ∀ j : Fin d, Fin (m j) → ℝ) (g : Fin d → ℕ) {j : Fin d} (h : g j < m j) :
    selectEndpoint e g j = e j ⟨g j, h⟩ := by
  simp [selectEndpoint, h]

/-- The finite $(\Lambda^j)_{j \in \alpha}$-variation sum of $f$ for coordinate interval families
`(m j, a j, b j)` and fixed coordinates $x^{\widetilde{\alpha}}$. -/
def variationFiniteSum {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ)
    (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ∑ g ∈ boxIndexFinset α m,
    ENNReal.ofReal
      (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
        ∏ j ∈ α, |Λ j (g j + 1)|)

theorem variationFiniteSum_def {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ)
    (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ α f m a b x =
      ∑ g ∈ boxIndexFinset α m,
        ENNReal.ofReal
          (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
            ∏ j ∈ α, |Λ j (g j + 1)|) := by
  rfl

/-- The $(\Lambda^{j_1}, \ldots, \Lambda^{j_p})$-variation
$V^\alpha_\Lambda(f, x^{\widetilde{\alpha}})$ with fixed $x^{\widetilde{\alpha}}$. -/
def sliceVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (m : Fin d → ℕ) (a : ∀ j, Fin (m j) → ℝ) (b : ∀ j, Fin (m j) → ℝ)
    (_ : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j)),
    variationFiniteSum Λ α f m a b x

theorem sliceVariation_def {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    sliceVariation Λ α f x =
      ⨆ (m : Fin d → ℕ) (a : ∀ j, Fin (m j) → ℝ) (b : ∀ j, Fin (m j) → ℝ)
        (_ : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j)),
        variationFiniteSum Λ α f m a b x := by
  rfl

/-- The $(\Lambda^{j_1}, \ldots, \Lambda^{j_p})$-variation
$V^\alpha_{\Lambda^{j_1}, \ldots, \Lambda^{j_p}}(f)$ over $x^{\widetilde{\alpha}} \in T^{d-p}$. -/
def indexSetVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ torusCube d, sliceVariation Λ α f x

theorem indexSetVariation_def {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) :
    indexSetVariation Λ α f = ⨆ x ∈ torusCube d, sliceVariation Λ α f x := by
  rfl

theorem variationFiniteSum_le_sliceVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) {m : Fin d → ℕ}
    {a b : ∀ j : Fin d, Fin (m j) → ℝ}
    (hab : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j)) (x : Fin d → ℝ) :
    variationFiniteSum Λ α f m a b x ≤ sliceVariation Λ α f x := by
  rw [sliceVariation_def]
  exact le_iSup_of_le m <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab le_rfl

theorem sliceVariation_le_indexSetVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ torusCube d) :
    sliceVariation Λ α f x ≤ indexSetVariation Λ α f := by
  rw [indexSetVariation_def]
  exact le_biSup (fun y ↦ sliceVariation Λ α f y) hx

theorem variationFiniteSum_le_indexSetVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) {m : Fin d → ℕ}
    {a b : ∀ j : Fin d, Fin (m j) → ℝ}
    (hab : ∀ j, IsTorusIntervalFamily (m j) (a j) (b j))
    {x : Fin d → ℝ} (hx : x ∈ torusCube d) :
    variationFiniteSum Λ α f m a b x ≤ indexSetVariation Λ α f :=
  (variationFiniteSum_le_sliceVariation Λ α f hab x).trans
    (sliceVariation_le_indexSetVariation Λ α f hx)

/-- The collection of all $2^d - 1$ nonempty coordinate subsets $\alpha \subseteq \{1, \ldots, d\}$.
-/
def nonemptyIndexSets (d : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Fin d)).powerset.filter (fun α ↦ α.Nonempty)

@[simp]
theorem mem_nonemptyIndexSets_iff {d : ℕ} {α : Finset (Fin d)} :
    α ∈ nonemptyIndexSets d ↔ α.Nonempty := by
  simp [nonemptyIndexSets]

/-- The number of nonempty coordinate index sets $\alpha \subseteq \{1, \ldots, d\}$ is $2^d - 1$.
-/
theorem card_nonemptyIndexSets_eq (d : ℕ) :
    (nonemptyIndexSets d).card = 2 ^ d - 1 := by
  have h : nonemptyIndexSets d =
      (Finset.univ : Finset (Fin d)).powerset.erase ∅ := by
    ext α
    simp only [mem_nonemptyIndexSets_iff, Finset.mem_erase, ne_eq, Finset.mem_powerset,
      Finset.subset_univ, and_true, Finset.ne_empty_iff_nonempty]
  rw [h, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

/-- The number of singleton coordinate index sets $\{i\} \subseteq \{1, \ldots, d\}$ is $d$. -/
theorem card_singleton_indexSets_eq (d : ℕ) :
    ((Finset.univ : Finset (Fin d)).image (fun i : Fin d ↦ ({i} : Finset (Fin d)))).card = d := by
  rw [Finset.card_image_of_injective _ (fun i j h ↦ Finset.singleton_injective h),
    Finset.card_univ, Fintype.card_fin]

/-- Total $(\Lambda^1, \ldots, \Lambda^d)$-variation on $T^d = [0, 2\pi]^d$. -/
def totalVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑ α ∈ nonemptyIndexSets d, indexSetVariation Λ α f

theorem totalVariation_def {d : ℕ} (Λ : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    totalVariation Λ f = ∑ α ∈ nonemptyIndexSets d, indexSetVariation Λ α f := by
  rfl

/-- The class $BV_{\Lambda^1, \ldots, \Lambda^d}$ of functions of total bounded
$(\Lambda^1, \ldots, \Lambda^d)$-variation on $T^d$. -/
def BVMulti {d : ℕ} (Λ : Fin d → ℕ → ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | totalVariation Λ f < ⊤}

@[simp]
theorem mem_bvMulti_iff {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ BVMulti Λ ↔ totalVariation Λ f < ⊤ := by
  rfl

theorem mem_bvMulti_iff_forall_nonempty {d : ℕ} {Λ : Fin d → ℕ → ℝ}
    {f : (Fin d → ℝ) → ℝ} :
    f ∈ BVMulti Λ ↔
      ∀ α : Finset (Fin d), α.Nonempty → indexSetVariation Λ α f < ⊤ := by
  simp only [mem_bvMulti_iff, totalVariation_def, ENNReal.sum_lt_top,
    mem_nonemptyIndexSets_iff]

/-- The shifted sequence $\Lambda_n := \{\lambda_s\}_{s=n}^\infty$, sending $s \ge 1$ to
$\lambda_{n + s - 1}$. -/
def shiftSeq (Λ : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  fun s ↦ Λ (n + s - 1)

@[simp]
theorem shiftSeq_apply (Λ : ℕ → ℝ) (n s : ℕ) :
    shiftSeq Λ n s = Λ (n + s - 1) := by
  rfl

theorem shiftSeq_one (Λ : ℕ → ℝ) (s : ℕ) :
    shiftSeq Λ 1 s = Λ s := by
  simp [shiftSeq]

/-- The shifted variation $V^\alpha_{\Lambda^{j_1}, \ldots, \Lambda_n^{j_k}, \ldots}(f)$. -/
def shiftedIndexSetVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (k : Fin d) (n : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  indexSetVariation (Function.update Λ k (shiftSeq (Λ k) n)) α f

theorem shiftedIndexSetVariation_def {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (α : Finset (Fin d)) (k : Fin d) (n : ℕ) (f : (Fin d → ℝ) → ℝ) :
    shiftedIndexSetVariation Λ α k n f =
      indexSetVariation (Function.update Λ k (shiftSeq (Λ k) n)) α f := by
  rfl

/-- The class $CV_{\Lambda^1, \ldots, \Lambda^d}$ of functions continuous in
$(\Lambda^1, \ldots, \Lambda^d)$-variation on $T^d$. -/
def CVMulti {d : ℕ} (Λ : Fin d → ℕ → ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | f ∈ BVMulti Λ ∧
    ∀ (α : Finset (Fin d)), α.Nonempty → ∀ k ∈ α,
      Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation Λ α k n f) atTop (𝓝 0)}

@[simp]
theorem mem_cvMulti_iff {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ CVMulti Λ ↔
      f ∈ BVMulti Λ ∧
        ∀ (α : Finset (Fin d)), α.Nonempty → ∀ k ∈ α,
          Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation Λ α k n f) atTop (𝓝 0) := by
  rfl

theorem cvMulti_subset_bvMulti {d : ℕ} (Λ : Fin d → ℕ → ℝ) :
    CVMulti Λ ⊆ BVMulti Λ := fun _ hf ↦ hf.1

/-- The $i$-th coordinate 1D variation $V^{\{i\}}_{\Lambda^i}(f)$. -/
def coordVariation {d : ℕ} (Λ : ℕ → ℝ) (i : Fin d)
    (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  indexSetVariation (fun _ ↦ Λ) {i} f

theorem coordVariation_def {d : ℕ} (Λ : ℕ → ℝ) (i : Fin d)
    (f : (Fin d → ℝ) → ℝ) :
    coordVariation Λ i f = indexSetVariation (fun _ ↦ Λ) {i} f := by
  rfl

/-- Partial $(\Lambda^1, \ldots, \Lambda^d)$-variation
$PV_{\Lambda^1, \ldots, \Lambda^d}(f) := \sum_{i=1}^d V^{\{i\}}_{\Lambda^i}(f)$. -/
def partialVariation {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin d, indexSetVariation Λ {i} f

theorem partialVariation_def {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    partialVariation Λ f = ∑ i : Fin d, indexSetVariation Λ {i} f := by
  rfl

/-- The class $PBV_{\Lambda^1, \ldots, \Lambda^d}$ of functions of bounded partial
$(\Lambda^1, \ldots, \Lambda^d)$-variation on $T^d$. -/
def PBVMulti {d : ℕ} (Λ : Fin d → ℕ → ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | partialVariation Λ f < ⊤}

@[simp]
theorem mem_pbvMulti_iff {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ PBVMulti Λ ↔ partialVariation Λ f < ⊤ := by
  rfl

theorem mem_pbvMulti_iff_forall {d : ℕ} {Λ : Fin d → ℕ → ℝ}
    {f : (Fin d → ℝ) → ℝ} :
    f ∈ PBVMulti Λ ↔ ∀ i : Fin d, indexSetVariation Λ {i} f < ⊤ := by
  simp [mem_pbvMulti_iff, partialVariation_def, ENNReal.sum_lt_top]

theorem bvMulti_subset_pbvMulti {d : ℕ} (Λ : Fin d → ℕ → ℝ) :
    BVMulti Λ ⊆ PBVMulti Λ := by
  intro f hf
  rw [mem_bvMulti_iff_forall_nonempty] at hf
  rw [mem_pbvMulti_iff_forall]
  intro i
  exact hf {i} (Finset.singleton_nonempty i)

/-- Isotropic total $\Lambda$-variation $V_\Lambda(f)$. -/
def totalVariationIso (d : ℕ) (Λ : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  totalVariation (fun _ ↦ Λ) f

theorem totalVariationIso_def (d : ℕ) (Λ : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    totalVariationIso d Λ f = totalVariation (fun _ ↦ Λ) f := by
  rfl

/-- Isotropic partial $\Lambda$-variation $PV_\Lambda(f)$. -/
def partialVariationIso (d : ℕ) (Λ : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  partialVariation (fun _ ↦ Λ) f

theorem partialVariationIso_def (d : ℕ) (Λ : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    partialVariationIso d Λ f = partialVariation (fun _ ↦ Λ) f := by
  rfl

/-- Isotropic class $BV_\Lambda$. -/
def BVLambda (d : ℕ) (Λ : ℕ → ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  BVMulti (d := d) (fun _ ↦ Λ)

/-- Isotropic class $CV_\Lambda$. -/
def CVLambda (d : ℕ) (Λ : ℕ → ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  CVMulti (d := d) (fun _ ↦ Λ)

/-- Isotropic class $PBV_\Lambda$. -/
def PBVLambda (d : ℕ) (Λ : ℕ → ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  PBVMulti (d := d) (fun _ ↦ Λ)

@[simp]
theorem mem_bvLambda_iff {d : ℕ} {Λ : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ BVLambda d Λ ↔ totalVariationIso d Λ f < ⊤ := by
  rfl

theorem mem_bvLambda_iff_forall_nonempty {d : ℕ} {Λ : ℕ → ℝ}
    {f : (Fin d → ℝ) → ℝ} :
    f ∈ BVLambda d Λ ↔
      ∀ α : Finset (Fin d), α.Nonempty → indexSetVariation (fun _ ↦ Λ) α f < ⊤ :=
  mem_bvMulti_iff_forall_nonempty

@[simp]
theorem mem_cvLambda_iff {d : ℕ} {Λ : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ CVLambda d Λ ↔
      f ∈ BVLambda d Λ ∧
        ∀ (α : Finset (Fin d)), α.Nonempty → ∀ k ∈ α,
          Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ Λ) α k n f)
            atTop (𝓝 0) := by
  rfl

@[simp]
theorem mem_pbvLambda_iff {d : ℕ} {Λ : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ PBVLambda d Λ ↔ partialVariationIso d Λ f < ⊤ := by
  rfl

theorem mem_pbvLambda_iff_forall {d : ℕ} {Λ : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ PBVLambda d Λ ↔ ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} f < ⊤ :=
  mem_pbvMulti_iff_forall

theorem cvLambda_subset_bvLambda (d : ℕ) (Λ : ℕ → ℝ) :
    CVLambda d Λ ⊆ BVLambda d Λ :=
  cvMulti_subset_bvMulti (fun _ ↦ Λ)

theorem bvLambda_subset_pbvLambda (d : ℕ) (Λ : ℕ → ℝ) :
    BVLambda d Λ ⊆ PBVLambda d Λ :=
  bvMulti_subset_pbvMulti (fun _ ↦ Λ)

/-- Admissibility conditions on a variation weight sequence $\Lambda = \{\lambda_n\}_{n=1}^\infty$:
$1 < \lambda_1 \le \lambda_2 \le \cdots$ and $\lim_{n \to \infty} \lambda_n = \infty$. -/
def IsProperLambdaSeq (Λ : ℕ → ℝ) : Prop :=
  1 < Λ 1 ∧ MonotoneOn Λ (Set.Ici 1) ∧ Tendsto Λ atTop atTop

theorem isProperLambdaSeq_iff (Λ : ℕ → ℝ) :
    IsProperLambdaSeq Λ ↔
      1 < Λ 1 ∧ MonotoneOn Λ (Set.Ici 1) ∧ Tendsto Λ atTop atTop := by
  rfl

theorem IsProperLambdaSeq.one_lt {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    {n : ℕ} (hn : 1 ≤ n) : 1 < Λ n :=
  hΛ.1.trans_le (hΛ.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hn)

theorem IsProperLambdaSeq.pos {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    {n : ℕ} (hn : 1 ≤ n) : 0 < Λ n :=
  zero_lt_one.trans (hΛ.one_lt hn)

/-- The harmonic weight sequence $H = \{n\}_{n=1}^\infty$. -/
def harmonicSeq : ℕ → ℝ := fun n ↦ (n : ℝ)

@[simp]
theorem harmonicSeq_apply (n : ℕ) : harmonicSeq n = (n : ℝ) := by
  rfl

theorem harmonicSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonicSeq n := by
  simp only [harmonicSeq_apply]
  positivity

/-- The constant weight sequence $\lambda_n \equiv 1$ corresponding to Hardy's $BV$. -/
def hardySeq : ℕ → ℝ := fun _ ↦ 1

@[simp]
theorem hardySeq_apply (n : ℕ) : hardySeq n = 1 := by
  rfl

/-- The class $BV_H$ of functions of bounded harmonic variation on $T^d$. -/
def BVH (d : ℕ) : Set ((Fin d → ℝ) → ℝ) := BVLambda d harmonicSeq

/-- The class $CV_H$ of functions continuous in harmonic variation on $T^d$. -/
def CVH (d : ℕ) : Set ((Fin d → ℝ) → ℝ) := CVLambda d harmonicSeq

/-- The class $PBV_H$ of functions of bounded partial harmonic variation on $T^d$. -/
def PBVH (d : ℕ) : Set ((Fin d → ℝ) → ℝ) := PBVLambda d harmonicSeq

@[simp]
theorem mem_bvH_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ BVH d ↔ f ∈ BVLambda d harmonicSeq := by
  rfl

@[simp]
theorem mem_cvH_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ CVH d ↔ f ∈ CVLambda d harmonicSeq := by
  rfl

@[simp]
theorem mem_pbvH_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ PBVH d ↔ f ∈ PBVLambda d harmonicSeq := by
  rfl

/-- Hardy's class $BV$ of functions of bounded variation on $T^d$. -/
def BVHardy (d : ℕ) : Set ((Fin d → ℝ) → ℝ) := BVLambda d hardySeq

/-- The class $PBV$ of functions of bounded partial variation on $T^d$. -/
def PBVHardy (d : ℕ) : Set ((Fin d → ℝ) → ℝ) := PBVLambda d hardySeq

theorem bvHardy_def (d : ℕ) : BVHardy d = BVLambda d hardySeq := by
  rfl

theorem pbvHardy_def (d : ℕ) : PBVHardy d = PBVLambda d hardySeq := by
  rfl

@[simp]
theorem mem_bvHardy_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ BVHardy d ↔ f ∈ BVLambda d hardySeq := by
  rfl

@[simp]
theorem mem_pbvHardy_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ PBVHardy d ↔ f ∈ PBVLambda d hardySeq := by
  rfl

theorem cvH_subset_bvH (d : ℕ) : CVH d ⊆ BVH d :=
  cvLambda_subset_bvLambda d harmonicSeq

theorem bvH_subset_pbvH (d : ℕ) : BVH d ⊆ PBVH d :=
  bvLambda_subset_pbvLambda d harmonicSeq

/-- The partial modulus of variation $v_i(n, f)$ ($i \in \{1, \ldots, d\}$) on $T^d$. -/
def partialModulusOfVariation {d : ℕ} (i : Fin d) (n : ℕ)
    (f : (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ torusCube d,
    ⨆ (m : ℕ) (_ : m ≤ n) (a : Fin m → ℝ) (b : Fin m → ℝ)
      (_ : IsTorusIntervalFamily m a b),
      ∑ j : Fin m,
        ENNReal.ofReal
          |f (Function.update x i (b j)) - f (Function.update x i (a j))|

theorem partialModulusOfVariation_def {d : ℕ} (i : Fin d) (n : ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    partialModulusOfVariation i n f =
      ⨆ x ∈ torusCube d,
        ⨆ (m : ℕ) (_ : m ≤ n) (a : Fin m → ℝ) (b : Fin m → ℝ)
          (_ : IsTorusIntervalFamily m a b),
          ∑ j : Fin m,
            ENNReal.ofReal
              |f (Function.update x i (b j)) - f (Function.update x i (a j))| := by
  rfl

@[simp]
theorem partialModulusOfVariation_zero {d : ℕ} (i : Fin d)
    (f : (Fin d → ℝ) → ℝ) :
    partialModulusOfVariation i 0 f = 0 := by
  rw [partialModulusOfVariation_def]
  refine le_antisymm
    (iSup₂_le fun x _ ↦ iSup₂_le fun m hm ↦ iSup_le fun a ↦ iSup_le fun b ↦
      iSup_le fun _ ↦ ?_) bot_le
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
  simp

theorem partialModulusOfVariation_mono {d : ℕ} (i : Fin d) {m n : ℕ}
    (hmn : m ≤ n) (f : (Fin d → ℝ) → ℝ) :
    partialModulusOfVariation i m f ≤ partialModulusOfVariation i n f := by
  rw [partialModulusOfVariation_def, partialModulusOfVariation_def]
  refine iSup₂_mono fun x _ ↦ iSup_mono fun k ↦ ?_
  exact iSup_le fun hkm ↦ le_iSup_of_le (hkm.trans hmn) le_rfl

/-! ## Periodicity Shifts, Interval Length Bounds, and Mixed-Difference Linearity -/

theorem IsCoordPeriodic.periodic_update {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (i : Fin d) (x : Fin d → ℝ) :
    Function.Periodic (fun t ↦ f (Function.update x i t)) (2 * Real.pi) := fun t ↦ by
  simpa only [Function.update_self, Function.update_idem] using hf i (Function.update x i t)

theorem IsCoordPeriodic.update_add_zsmul {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (i : Fin d) (x : Fin d → ℝ) (k : ℤ) :
    f (Function.update x i (x i + k • (2 * Real.pi))) = f x := by
  simpa only [Function.update_eq_self] using (hf.periodic_update i x).zsmul k (x i)

theorem IsCoordPeriodic.update_add_int_mul {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (i : Fin d) (x : Fin d → ℝ) (k : ℤ) :
    f (Function.update x i (x i + (k : ℝ) * (2 * Real.pi))) = f x := by
  simpa only [zsmul_eq_mul] using hf.update_add_zsmul i x k

theorem IsCoordPeriodic.add_int_mul {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (x : Fin d → ℝ) (k : Fin d → ℤ) :
    f (fun i ↦ x i + (k i : ℝ) * (2 * Real.pi)) = f x := by
  have hstep : ∀ n : ℕ, n ≤ d →
      f (fun i ↦ if i.val < n then x i + (k i : ℝ) * (2 * Real.pi) else x i) = f x := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      let i₀ : Fin d := ⟨m, hn⟩
      let y : Fin d → ℝ :=
        fun i ↦ if i.val < m then x i + (k i : ℝ) * (2 * Real.pi) else x i
      have hupd :
          (fun i ↦ if i.val < m + 1 then x i + (k i : ℝ) * (2 * Real.pi) else x i) =
            Function.update y i₀ (y i₀ + (k i₀ : ℝ) * (2 * Real.pi)) := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [y, i₀]
        · have hj' : j.val ≠ m := fun h ↦ hj (Fin.ext h)
          simp [y, hj, show (j.val < m + 1) ↔ (j.val < m) by omega]
      rw [hupd, hf.update_add_int_mul i₀ y (k i₀)]
      exact ih (Nat.le_of_succ_le hn)
  simpa using hstep d le_rfl

theorem isTorusIntervalFamily_two {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (h₁ : x₁ < y₁) (h₁₂ : y₁ ≤ x₂) (h₂ : x₂ < y₂) (hy₂ : y₂ ≤ 2 * Real.pi) :
    IsTorusIntervalFamily 2 ![x₁, x₂] ![y₁, y₂] := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact ⟨hx₁, h₁, le_trans h₁₂ (le_trans h₂.le hy₂)⟩
    · exact ⟨le_trans hx₁ (le_trans h₁.le h₁₂), h₂, hy₂⟩
  · dsimp only; rw [Set.disjoint_left]; intro z hz₁ hz₂
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith

theorem isTorusIntervalFamily_ofOrdered {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hlt : ∀ i, a i < b i) (hb : ∀ i, b i ≤ 2 * Real.pi)
    (hord : ∀ i j : Fin m, i < j → b i ≤ a j) :
    IsTorusIntervalFamily m a b := by
  refine ⟨fun k ↦ ⟨ha k, hlt k, hb k⟩, fun i j hij ↦ ?_⟩
  dsimp only; rw [Set.disjoint_left]; intro z hz₁ hz₂
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [hord i j h, hz₁.2, hz₂.1]
  · linarith [hord j i h, hz₁.1, hz₂.2]

theorem IsTorusIntervalFamily.sum_length_le {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) (s : Finset (Fin m)) {L R : ℝ} (hLR : L ≤ R)
    (hL : ∀ i ∈ s, L ≤ a i) (hR : ∀ i ∈ s, b i ≤ R) :
    ∑ i ∈ s, (b i - a i) ≤ R - L := by
  classical
  have main : ∀ n : ℕ, ∀ s : Finset (Fin m), s.card = n →
      ∀ {L R : ℝ}, L ≤ R → (∀ i ∈ s, L ≤ a i) → (∀ i ∈ s, b i ≤ R) →
        ∑ i ∈ s, (b i - a i) ≤ R - L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard L R hLR hL hR
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp; linarith
      · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image b hne
        have hdisj : ∀ j ∈ s.erase i₀, b j ≤ a i₀ := by
          intro j hj; by_contra hlt; push Not at hlt
          have hmem : (max (a i₀) (a j) + b j) / 2 ∈
              Set.Ioo (a i₀) (b i₀) ∩ Set.Ioo (a j) (b j) := by
            have h1 : max (a i₀) (a j) < b j := max_lt hlt (hab.1 j).2.1
            have h2 : b j ≤ b i₀ := hmax j (Finset.mem_of_mem_erase hj)
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
              linarith [le_max_left (a i₀) (a j), le_max_right (a i₀) (a j)]
          exact Set.disjoint_left.mp (hab.2 (Finset.ne_of_mem_erase hj)) hmem.2 hmem.1
        have hlt_c : (s.erase i₀).card < n := by
          rw [Finset.card_erase_of_mem hi₀, hcard]
          exact Nat.sub_lt (hcard ▸ Finset.card_pos.mpr hne) Nat.zero_lt_one
        have ih_b := ih _ hlt_c _ rfl (hL i₀ hi₀)
          (fun j hj ↦ hL j (Finset.mem_of_mem_erase hj)) hdisj
        rw [← Finset.add_sum_erase s (fun i ↦ b i - a i) hi₀]
        linarith [hR i₀ hi₀]
  exact main s.card s rfl hLR hL hR

theorem IsTorusIntervalFamily.sum_length_le_two_pi {m : ℕ} {a b : Fin m → ℝ}
    (hab : IsTorusIntervalFamily m a b) : ∑ i : Fin m, (b i - a i) ≤ 2 * Real.pi := by
  simpa only [sub_zero] using hab.sum_length_le Finset.univ Real.two_pi_pos.le
    (fun i _ ↦ (hab.1 i).1) (fun i _ ↦ (hab.1 i).2.2)

@[simp] theorem mixedDiff_zero {d : ℕ} (α : Finset (Fin d)) (a b x : Fin d → ℝ) :
    mixedDiff (0 : (Fin d → ℝ) → ℝ) α a b x = 0 := by simp [mixedDiff]

@[simp] theorem mixedDiff_neg {d : ℕ} (f : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) :
    mixedDiff (-f) α a b x = -mixedDiff f α a b x := by simp [mixedDiff, Finset.sum_neg_distrib]

@[simp] theorem mixedDiff_add {d : ℕ} (f g : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) :
    mixedDiff (f + g) α a b x = mixedDiff f α a b x + mixedDiff g α a b x := by
  simp only [mixedDiff_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem mixedDiff_sub {d : ℕ} (f g : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) :
    mixedDiff (f - g) α a b x = mixedDiff f α a b x - mixedDiff g α a b x := by
  simp only [sub_eq_add_neg, mixedDiff_add, mixedDiff_neg]

@[simp] theorem mixedDiff_smul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) :
    mixedDiff (fun y ↦ c * f y) α a b x = c * mixedDiff f α a b x := by
  simp only [mixedDiff_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem shiftSeq_apply_one (Λ : ℕ → ℝ) {k : ℕ} (_ : 1 ≤ k) : shiftSeq Λ k 1 = Λ k := by
  simp [shiftSeq]

theorem shiftSeq_shiftSeq (Λ : ℕ → ℝ) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (n : ℕ) :
    shiftSeq (shiftSeq Λ k) j n = shiftSeq Λ (k + j - 1) n := by
  simp only [shiftSeq_apply]; congr 1; omega

theorem IsProperLambdaSeq.mono {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : Λ a ≤ Λ b :=
  hΛ.2.1 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab

theorem IsProperLambdaSeq.shiftSeq {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    {k : ℕ} (hk : 1 ≤ k) : IsProperLambdaSeq (shiftSeq Λ k) := by
  refine ⟨(shiftSeq_apply_one Λ hk) ▸ hΛ.one_lt hk, fun a ha b _ hab ↦ ?_, ?_⟩
  · exact hΛ.mono (by have : 1 ≤ a := ha; omega) (by omega)
  · exact hΛ.2.2.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩)

/-! ## Coordinate Projections, Uniform Oscillation Bounds, and Weight Operations -/

theorem indexSetVariation_comp_proj_eq_zero {d : ℕ} (Λ : Fin d → ℕ → ℝ)
    {α : Finset (Fin d)} (hα : α.Nonempty) (i₀ : Fin d) (hne : α ≠ {i₀}) (g : ℝ → ℝ) :
    indexSetVariation Λ α (fun x ↦ g (x i₀)) = 0 := by
  have hk : ∃ k ∈ α, k ≠ i₀ := by
    by_contra hcon; push Not at hcon
    exact hne (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hα, hcon⟩)
  rcases hk with ⟨k, hkα, hki⟩
  have hzero : ∀ a' b' x' : Fin d → ℝ, mixedDiff (fun y ↦ g (y i₀)) α a' b' x' = 0 := by
    intro a' b' x'; rw [mixedDiff_eq_sum_singleton_erase _ hkα]
    exact Finset.sum_eq_zero fun β _ ↦ by
      rw [mixedDiff_singleton, Function.update_of_ne hki.symm, Function.update_of_ne hki.symm,
        sub_self, mul_zero]
  simp [indexSetVariation_def, sliceVariation_def, variationFiniteSum_def, hzero]

theorem totalVariationIso_comp_proj {d : ℕ} (Λ : ℕ → ℝ) (i₀ : Fin d) (g : ℝ → ℝ) :
    totalVariationIso d Λ (fun x ↦ g (x i₀)) =
      indexSetVariation (fun _ ↦ Λ) {i₀} (fun x ↦ g (x i₀)) := by
  rw [totalVariationIso_def, totalVariation_def, Finset.sum_eq_single {i₀}]
  · exact fun α hα hne ↦
      indexSetVariation_comp_proj_eq_zero _ (mem_nonemptyIndexSets_iff.mp hα) i₀ hne g
  · exact fun h ↦ False.elim (h (mem_nonemptyIndexSets_iff.mpr (Finset.singleton_nonempty i₀)))

theorem partialVariationIso_comp_proj {d : ℕ} (Λ : ℕ → ℝ) (i₀ : Fin d) (g : ℝ → ℝ) :
    partialVariationIso d Λ (fun x ↦ g (x i₀)) =
      indexSetVariation (fun _ ↦ Λ) {i₀} (fun x ↦ g (x i₀)) := by
  rw [partialVariationIso_def, partialVariation_def, Finset.sum_eq_single i₀]
  · exact fun i _ hi ↦ indexSetVariation_comp_proj_eq_zero _ (Finset.singleton_nonempty i) i₀
      (fun h ↦ hi (Finset.singleton_injective h)) g
  · exact fun h ↦ False.elim (h (Finset.mem_univ i₀))

private lemma abs_sub_update_le_of_lt {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    {i : Fin d} (hfin : indexSetVariation Λ {i} f < ⊤) (hΛ : Λ i 1 ≠ 0)
    {x : Fin d → ℝ} (hx : x ∈ torusCube d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 2 * Real.pi) :
    |f (Function.update x i b) - f (Function.update x i a)| ≤
      |Λ i 1| * (indexSetVariation Λ {i} f).toReal := by
  let m : Fin d → ℕ := fun j ↦ if j = i then 1 else 0
  let famA : ∀ j : Fin d, Fin (m j) → ℝ :=
    fun j ↦ if h : j = i then fun _ ↦ a else fun k ↦ Fin.elim0 (k.cast (by simp [m, h]))
  let famB : ∀ j : Fin d, Fin (m j) → ℝ :=
    fun j ↦ if h : j = i then fun _ ↦ b else fun k ↦ Fin.elim0 (k.cast (by simp [m, h]))
  have hfam : ∀ j, IsTorusIntervalFamily (m j) (famA j) (famB j) := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      have hm : m j = 1 := by simp [m]
      refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ (hne (Fin.ext (by
        have := k₁.isLt; have := k₂.isLt; omega))).elim⟩
      simp only [m, famA, famB, ↓reduceDIte]; exact ⟨ha, hab, hb⟩
    · have hm : m j = 0 := by simp [m, hj]
      refine ⟨fun k ↦ False.elim (by have := k.isLt; omega),
        fun k₁ ↦ False.elim (by have := k₁.isLt; omega)⟩
  let g0 : Fin d → ℕ := fun _ ↦ 0
  have hg0 : g0 ∈ boxIndexFinset {i} m :=
    mem_boxIndexFinset_iff.mpr ⟨fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [m, g0],
      fun _ _ ↦ rfl⟩
  have hsingle := (Finset.single_le_sum (f := fun g ↦ ENNReal.ofReal
    (|mixedDiff f {i} (selectEndpoint famA g) (selectEndpoint famB g) x| /
      ∏ j ∈ ({i} : Finset (Fin d)), |Λ j (g j + 1)|)) (fun _ _ ↦ bot_le) hg0).trans
    (variationFiniteSum_le_indexSetVariation Λ {i} f hfam hx)
  have ha_sel : selectEndpoint famA g0 i = a := by
    rw [selectEndpoint_apply_of_lt _ _ (by simp [m, g0])]; simp [famA]
  have hb_sel : selectEndpoint famB g0 i = b := by
    rw [selectEndpoint_apply_of_lt _ _ (by simp [m, g0])]; simp [famB]
  rw [mixedDiff_singleton, ha_sel, hb_sel, Finset.prod_singleton] at hsingle
  simp only [g0, zero_add] at hsingle
  exact ((div_le_iff₀ (abs_pos.mpr hΛ)).mp
    ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hsingle)).trans_eq (mul_comm _ _)

theorem abs_sub_update_le_indexSetVariation {d : ℕ} {Λ : Fin d → ℕ → ℝ}
    {f : (Fin d → ℝ) → ℝ} {i : Fin d} (hfin : indexSetVariation Λ {i} f < ⊤) (hΛ : Λ i 1 ≠ 0)
    {x : Fin d → ℝ} (hx : x ∈ torusCube d) {a b : ℝ} (ha : a ∈ torusInterval)
    (hb : b ∈ torusInterval) :
    |f (Function.update x i b) - f (Function.update x i a)| ≤
      |Λ i 1| * (indexSetVariation Λ {i} f).toReal := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact abs_sub_update_le_of_lt hfin hΛ hx ha.1 hab hb.2
  · simp only [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm]; exact abs_sub_update_le_of_lt hfin hΛ hx hb.1 hba ha.2

theorem PBVMulti.abs_sub_le_torusCube {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVMulti Λ) (hΛ : ∀ i : Fin d, Λ i 1 ≠ 0) {x y : Fin d → ℝ}
    (hx : x ∈ torusCube d) (hy : y ∈ torusCube d) :
    |f x - f y| ≤ ∑ i : Fin d, |Λ i 1| * (indexSetVariation Λ {i} f).toReal := by
  have hfin := mem_pbvMulti_iff_forall.mp hf
  let z : ℕ → Fin d → ℝ := fun n j ↦ if j.val < n then x j else y j
  have hz_mem : ∀ n : ℕ, z n ∈ torusCube d := fun n ↦ mem_torusCube_iff.mpr fun j ↦ by
    by_cases hj : j.val < n <;> simp [z, hj, mem_torusCube_iff.mp hx j, mem_torusCube_iff.mp hy j]
  have hstep : ∀ n : ℕ, n ≤ d →
      |f (z n) - f y| ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < n),
        |Λ i 1| * (indexSetVariation Λ {i} f).toReal := by
    intro n hn; induction n with
    | zero => simp [show z 0 = y from by ext j; simp [z]]
    | succ m ih =>
      let i₀ : Fin d := ⟨m, hn⟩
      have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin d ↦ i.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i₀]; omega
      have hz_succ : z (m + 1) = Function.update (z m) i₀ (x i₀) := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [z, i₀]
        · have hj' : j.val ≠ m := fun h ↦ hj (Fin.ext h)
          simp [z, hj, show (j.val < m + 1) ↔ (j.val < m) by omega]
      have hz_prev : z m = Function.update (z m) i₀ (y i₀) := by
        ext j; by_cases hj : j = i₀ <;> simp [z, hj, i₀]
      have hdiff : |f (z (m + 1)) - f (z m)| ≤
          |Λ i₀ 1| * (indexSetVariation Λ {i₀} f).toReal := by
        rw [hz_succ]; nth_rw 2 [hz_prev]
        exact abs_sub_update_le_indexSetVariation (hfin i₀) (hΛ i₀) (hz_mem m)
          (mem_torusCube_iff.mp hy i₀) (mem_torusCube_iff.mp hx i₀)
      rw [hfilt, Finset.sum_insert (by simp [i₀] : i₀ ∉ _)]
      linarith [abs_sub_le (f (z (m + 1))) (f (z m)) (f y), ih (Nat.le_of_succ_le hn)]
  have hfd : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ := by ext j; simp
  simpa [show z d = x from by ext j; simp [z, j.isLt], hfd] using hstep d le_rfl

theorem PBVLambda.abs_sub_le_torusCube {d : ℕ} {Λ : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVLambda d Λ) (hΛ : Λ 1 ≠ 0) {x y : Fin d → ℝ}
    (hx : x ∈ torusCube d) (hy : y ∈ torusCube d) :
    |f x - f y| ≤ |Λ 1| * (partialVariationIso d Λ f).toReal := by
  refine (PBVMulti.abs_sub_le_torusCube hf (fun _ ↦ hΛ) hx hy).trans_eq ?_
  rw [← Finset.mul_sum, partialVariationIso_def, partialVariation_def,
    ENNReal.toReal_sum (fun i _ ↦ (mem_pbvLambda_iff_forall.mp hf i).ne)]

theorem PBVLambda.abs_sub_le_of_isCoordPeriodic {d : ℕ} {Λ : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVLambda d Λ) (hper : IsCoordPeriodic f) (hΛ : Λ 1 ≠ 0) (x y : Fin d → ℝ) :
    |f x - f y| ≤ |Λ 1| * (partialVariationIso d Λ f).toReal := by
  have mod_ex : ∀ u : Fin d → ℝ, ∃ u' ∈ torusCube d, f u' = f u := fun u ↦ by
    let k : Fin d → ℤ := fun i ↦ -⌊u i / (2 * Real.pi)⌋
    refine ⟨fun i ↦ u i + (k i : ℝ) * (2 * Real.pi), mem_torusCube_iff.mpr fun i ↦ ?_,
      hper.add_int_mul u k⟩
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (u i / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (u i / (2 * Real.pi)))
    dsimp [k]; push_cast; exact ⟨by linarith, by linarith⟩
  rcases mod_ex x with ⟨x', hx', hfx⟩; rcases mod_ex y with ⟨y', hy', hfy⟩
  rw [← hfx, ← hfy]; exact PBVLambda.abs_sub_le_torusCube hf hΛ hx' hy'

theorem PBVLambda.abs_le_of_isCoordPeriodic {d : ℕ} {Λ : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVLambda d Λ) (hper : IsCoordPeriodic f) (hΛ : Λ 1 ≠ 0) (x : Fin d → ℝ) :
    |f x| ≤ |f 0| + |Λ 1| * (partialVariationIso d Λ f).toReal := by
  have hsub := PBVLambda.abs_sub_le_of_isCoordPeriodic hf hper hΛ x 0
  calc |f x| = |f x - f 0 + f 0| := by ring_nf
    _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
    _ ≤ |f 0| + |Λ 1| * (partialVariationIso d Λ f).toReal := by linarith [hsub]

theorem variationFiniteSum_le_of_abs_le {d : ℕ} {Λ₁ Λ₂ : Fin d → ℕ → ℝ}
    (hΛ : ∀ j : Fin d, ∀ k ≥ 1, Λ₁ j k ≠ 0 ∧ |Λ₁ j k| ≤ |Λ₂ j k|) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ₂ α f m a b x ≤ variationFiniteSum Λ₁ α f m a b x := by
  rw [variationFiniteSum_def, variationFiniteSum_def]
  exact Finset.sum_le_sum fun g _ ↦ ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_left
    (abs_nonneg _) (Finset.prod_pos fun j _ ↦ abs_pos.mpr (hΛ j (g j + 1) (by omega)).1)
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ (hΛ j (g j + 1) (by omega)).2)

theorem indexSetVariation_le_of_abs_le {d : ℕ} {Λ₁ Λ₂ : Fin d → ℕ → ℝ}
    (hΛ : ∀ j : Fin d, ∀ k ≥ 1, Λ₁ j k ≠ 0 ∧ |Λ₁ j k| ≤ |Λ₂ j k|) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) :
    indexSetVariation Λ₂ α f ≤ indexSetVariation Λ₁ α f :=
  iSup₂_mono fun x _ ↦ iSup_mono fun m ↦ iSup_mono fun a ↦ iSup_mono fun b ↦
    iSup_mono fun _ ↦ variationFiniteSum_le_of_abs_le hΛ α f m a b x

theorem totalVariation_le_of_abs_le {d : ℕ} {Λ₁ Λ₂ : Fin d → ℕ → ℝ}
    (hΛ : ∀ j : Fin d, ∀ k ≥ 1, Λ₁ j k ≠ 0 ∧ |Λ₁ j k| ≤ |Λ₂ j k|) (f : (Fin d → ℝ) → ℝ) :
    totalVariation Λ₂ f ≤ totalVariation Λ₁ f :=
  Finset.sum_le_sum fun α _ ↦ indexSetVariation_le_of_abs_le hΛ α f

theorem partialVariation_le_of_abs_le {d : ℕ} {Λ₁ Λ₂ : Fin d → ℕ → ℝ}
    (hΛ : ∀ j : Fin d, ∀ k ≥ 1, Λ₁ j k ≠ 0 ∧ |Λ₁ j k| ≤ |Λ₂ j k|) (f : (Fin d → ℝ) → ℝ) :
    partialVariation Λ₂ f ≤ partialVariation Λ₁ f :=
  Finset.sum_le_sum fun i _ ↦ indexSetVariation_le_of_abs_le hΛ {i} f

theorem bvMulti_subset_of_abs_le {d : ℕ} {Λ₁ Λ₂ : Fin d → ℕ → ℝ}
    (hΛ : ∀ j : Fin d, ∀ k ≥ 1, Λ₁ j k ≠ 0 ∧ |Λ₁ j k| ≤ |Λ₂ j k|) :
    BVMulti Λ₁ ⊆ BVMulti Λ₂ := fun _ hf ↦ (totalVariation_le_of_abs_le hΛ _).trans_lt hf

theorem pbvMulti_subset_of_abs_le {d : ℕ} {Λ₁ Λ₂ : Fin d → ℕ → ℝ}
    (hΛ : ∀ j : Fin d, ∀ k ≥ 1, Λ₁ j k ≠ 0 ∧ |Λ₁ j k| ≤ |Λ₂ j k|) :
    PBVMulti Λ₁ ⊆ PBVMulti Λ₂ := fun _ hf ↦ (partialVariation_le_of_abs_le hΛ _).trans_lt hf

theorem variationFiniteSum_const_mul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (Λ : ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ)
    (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum (fun _ k ↦ c * Λ k) α f m a b x =
      (ENNReal.ofReal |c|)⁻¹ ^ α.card * variationFiniteSum (fun _ ↦ Λ) α f m a b x := by
  rw [variationFiniteSum_def, variationFiniteSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hprod : (∏ j ∈ α, |c * Λ (g j + 1)|) = |c| ^ α.card * ∏ j ∈ α, |Λ (g j + 1)| := by
    simp only [abs_mul, Finset.prod_mul_distrib, Finset.prod_const]
  have hrew : |mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| /
        (|c| ^ α.card * ∏ j ∈ α, |Λ (g j + 1)|) =
      (|c| ^ α.card)⁻¹ *
        (|mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x| / ∏ j ∈ α, |Λ (g j + 1)|) := by
    ring
  rw [hprod, hrew, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (abs_nonneg c) _)),
    ← inv_pow |c| α.card, ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg c)),
    ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc)]

theorem indexSetVariation_const_mul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (Λ : ℕ → ℝ)
    (α : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    indexSetVariation (fun _ k ↦ c * Λ k) α f =
      (ENNReal.ofReal |c|)⁻¹ ^ α.card * indexSetVariation (fun _ ↦ Λ) α f := by
  simp only [indexSetVariation_def, sliceVariation_def, variationFiniteSum_const_mul hc,
    ← ENNReal.mul_iSup]

theorem partialVariationIso_const_mul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (Λ : ℕ → ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    partialVariationIso d (fun k ↦ c * Λ k) f =
      (ENNReal.ofReal |c|)⁻¹ * partialVariationIso d Λ f := by
  simp only [partialVariationIso_def, partialVariation_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa using indexSetVariation_const_mul hc Λ {i} f

theorem bvLambda_eq_bvHardy_of_bounds (d : ℕ) {Λ : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hlow : ∀ k ≥ 1, c ≤ |Λ k|) (hhigh : ∀ k ≥ 1, |Λ k| ≤ C) :
    BVLambda d Λ = BVHardy d := by
  have hC_pos : 0 < C := lt_of_lt_of_le hc ((hlow 1 le_rfl).trans (hhigh 1 le_rfl))
  have hconst : ∀ r : ℝ, r ≠ 0 → BVLambda d (fun k ↦ r * hardySeq k) = BVHardy d := fun r hr ↦ by
    ext f; simp only [mem_bvLambda_iff, mem_bvHardy_iff, totalVariationIso_def, totalVariation_def,
      ENNReal.sum_lt_top, mem_nonemptyIndexSets_iff]
    refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
    · have hpos : (ENNReal.ofReal |r|)⁻¹ ^ α.card ≠ 0 :=
        pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      exact (ENNReal.mul_lt_top_iff.mp (indexSetVariation_const_mul hr hardySeq α f ▸ h α hα)).elim
        (fun ⟨_, ht⟩ ↦ ht) fun h0 ↦ h0.elim (fun h1 ↦ absurd h1 hpos) (· ▸ ENNReal.zero_lt_top)
    · rw [indexSetVariation_const_mul hr hardySeq α f]
      exact ENNReal.mul_lt_top
        (ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (abs_pos.mpr hr))))
        (h α hα)
  ext f; refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [← hconst C hC_pos.ne']
    exact bvMulti_subset_of_abs_le (fun _ k hk ↦ ⟨abs_pos.mp (hc.trans_le (hlow k hk)),
      by simpa [hardySeq_apply, abs_of_pos hC_pos] using hhigh k hk⟩) hf
  · rw [← hconst c hc.ne'] at hf
    exact bvMulti_subset_of_abs_le (fun _ k hk ↦ ⟨by simp [hardySeq_apply, hc.ne'],
      by simpa [hardySeq_apply, abs_of_pos hc] using hlow k hk⟩) hf

theorem pbvLambda_eq_pbvHardy_of_bounds (d : ℕ) {Λ : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hlow : ∀ k ≥ 1, c ≤ |Λ k|) (hhigh : ∀ k ≥ 1, |Λ k| ≤ C) :
    PBVLambda d Λ = PBVHardy d := by
  have hC_pos : 0 < C := lt_of_lt_of_le hc ((hlow 1 le_rfl).trans (hhigh 1 le_rfl))
  have hconst : ∀ r : ℝ, r ≠ 0 → PBVLambda d (fun k ↦ r * hardySeq k) = PBVHardy d := fun r hr ↦ by
    ext f; simp only [mem_pbvLambda_iff, mem_pbvHardy_iff, partialVariationIso_const_mul hr]
    refine ⟨fun h ↦ (ENNReal.mul_lt_top_iff.mp h).elim (fun ⟨_, ht⟩ ↦ ht) fun h0 ↦ h0.elim
        (fun h1 ↦ absurd h1 (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
        (· ▸ ENNReal.zero_lt_top),
      fun h ↦ ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (abs_pos.mpr hr)))
        h⟩
  ext f; refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [← hconst C hC_pos.ne']
    exact pbvMulti_subset_of_abs_le (fun _ k hk ↦ ⟨abs_pos.mp (hc.trans_le (hlow k hk)),
      by simpa [hardySeq_apply, abs_of_pos hC_pos] using hhigh k hk⟩) hf
  · rw [← hconst c hc.ne'] at hf
    exact pbvMulti_subset_of_abs_le (fun _ k hk ↦ ⟨by simp [hardySeq_apply, hc.ne'],
      by simpa [hardySeq_apply, abs_of_pos hc] using hlow k hk⟩) hf

/-! ## Seminorm Properties and Linear Structure -/

@[simp] theorem variationFiniteSum_zero {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ α 0 m a b x = 0 := by simp [variationFiniteSum]

@[simp] theorem indexSetVariation_zero {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d)) :
    indexSetVariation Λ α 0 = 0 := by simp [indexSetVariation, sliceVariation]

@[simp] theorem totalVariation_zero {d : ℕ} (Λ : Fin d → ℕ → ℝ) :
    totalVariation Λ 0 = 0 := by simp [totalVariation]

@[simp] theorem partialVariation_zero {d : ℕ} (Λ : Fin d → ℕ → ℝ) :
    partialVariation Λ 0 = 0 := by simp [partialVariation]

@[simp] theorem variationFiniteSum_neg {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ α (-f) m a b x = variationFiniteSum Λ α f m a b x := by
  simp [variationFiniteSum]

@[simp] theorem indexSetVariation_neg {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) :
    indexSetVariation Λ α (-f) = indexSetVariation Λ α f := by
  simp [indexSetVariation, sliceVariation]

@[simp] theorem totalVariation_neg {d : ℕ} (Λ : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    totalVariation Λ (-f) = totalVariation Λ f := by simp [totalVariation]

@[simp] theorem partialVariation_neg {d : ℕ} (Λ : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    partialVariation Λ (-f) = partialVariation Λ f := by simp [partialVariation]

@[simp] theorem variationFiniteSum_smul {d : ℕ} (c : ℝ) (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ α (fun y ↦ c * f y) m a b x =
      ENNReal.ofReal |c| * variationFiniteSum Λ α f m a b x := by
  simp only [variationFiniteSum_def, mixedDiff_smul, abs_mul, mul_div_assoc,
    ENNReal.ofReal_mul (abs_nonneg c), Finset.mul_sum]

@[simp] theorem indexSetVariation_smul {d : ℕ} (c : ℝ) (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f : (Fin d → ℝ) → ℝ) :
    indexSetVariation Λ α (fun y ↦ c * f y) = ENNReal.ofReal |c| * indexSetVariation Λ α f := by
  simp only [indexSetVariation_def, sliceVariation_def, variationFiniteSum_smul, ← ENNReal.mul_iSup]

@[simp] theorem totalVariation_smul {d : ℕ} (c : ℝ) (Λ : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    totalVariation Λ (fun y ↦ c * f y) = ENNReal.ofReal |c| * totalVariation Λ f := by
  simp [totalVariation_def, Finset.mul_sum]

@[simp] theorem partialVariation_smul {d : ℕ} (c : ℝ) (Λ : Fin d → ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    partialVariation Λ (fun y ↦ c * f y) = ENNReal.ofReal |c| * partialVariation Λ f := by
  simp [partialVariation_def, Finset.mul_sum]

theorem variationFiniteSum_add_le {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f g : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ) :
    variationFiniteSum Λ α (f + g) m a b x ≤
      variationFiniteSum Λ α f m a b x + variationFiniteSum Λ α g m a b x := by
  simp only [variationFiniteSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun gidx _ ↦ ?_
  rw [mixedDiff_add]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)

theorem indexSetVariation_add_le {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f g : (Fin d → ℝ) → ℝ) :
    indexSetVariation Λ α (f + g) ≤ indexSetVariation Λ α f + indexSetVariation Λ α g :=
  iSup₂_le fun x hx ↦ iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦
    (variationFiniteSum_add_le Λ α f g m a b x).trans (add_le_add
      (variationFiniteSum_le_indexSetVariation Λ α f hab hx)
      (variationFiniteSum_le_indexSetVariation Λ α g hab hx))

theorem totalVariation_add_le {d : ℕ} (Λ : Fin d → ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ) :
    totalVariation Λ (f + g) ≤ totalVariation Λ f + totalVariation Λ g := by
  simp only [totalVariation_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun α _ ↦ indexSetVariation_add_le Λ α f g

theorem partialVariation_add_le {d : ℕ} (Λ : Fin d → ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ) :
    partialVariation Λ (f + g) ≤ partialVariation Λ f + partialVariation Λ g := by
  simp only [partialVariation_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ indexSetVariation_add_le Λ {i} f g

theorem partialVariation_sub_le {d : ℕ} (Λ : Fin d → ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ) :
    partialVariation Λ (f - g) ≤ partialVariation Λ f + partialVariation Λ g := by
  simpa only [sub_eq_add_neg, partialVariation_neg] using partialVariation_add_le Λ f (-g)

theorem zero_mem_bvMulti {d : ℕ} (Λ : Fin d → ℕ → ℝ) :
    (0 : (Fin d → ℝ) → ℝ) ∈ BVMulti Λ := by simp

theorem BVMulti.neg {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ BVMulti Λ) :
    -f ∈ BVMulti Λ := by simpa using hf

theorem BVMulti.add {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : f ∈ BVMulti Λ) (hg : g ∈ BVMulti Λ) : f + g ∈ BVMulti Λ :=
  (totalVariation_add_le Λ f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem BVMulti.sub {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : f ∈ BVMulti Λ) (hg : g ∈ BVMulti Λ) : f - g ∈ BVMulti Λ := by
  rw [sub_eq_add_neg]; exact BVMulti.add hf (BVMulti.neg hg)

theorem BVMulti.smul {d : ℕ} {Λ : Fin d → ℕ → ℝ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ BVMulti Λ) : (fun y ↦ c * f y) ∈ BVMulti Λ := by
  rw [mem_bvMulti_iff, totalVariation_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

theorem zero_mem_pbvMulti {d : ℕ} (Λ : Fin d → ℕ → ℝ) :
    (0 : (Fin d → ℝ) → ℝ) ∈ PBVMulti Λ := by simp

theorem PBVMulti.neg {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ PBVMulti Λ) :
    -f ∈ PBVMulti Λ := by simpa using hf

theorem PBVMulti.add {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVMulti Λ) (hg : g ∈ PBVMulti Λ) : f + g ∈ PBVMulti Λ :=
  (partialVariation_add_le Λ f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem PBVMulti.sub {d : ℕ} {Λ : Fin d → ℕ → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVMulti Λ) (hg : g ∈ PBVMulti Λ) : f - g ∈ PBVMulti Λ := by
  rw [sub_eq_add_neg]; exact PBVMulti.add hf (PBVMulti.neg hg)

theorem PBVMulti.smul {d : ℕ} {Λ : Fin d → ℕ → ℝ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVMulti Λ) : (fun y ↦ c * f y) ∈ PBVMulti Λ := by
  rw [mem_pbvMulti_iff, partialVariation_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf


/-! ## Non-Degenerate and Negative Carrier Witnesses -/

/-- Non-degenerate inhabitant of `IsTorusIntervalFamily` on $[0, 2\pi]$. -/
theorem exists_torusIntervalFamily_nonempty :
    ∃ a b : Fin 1 → ℝ, IsTorusIntervalFamily 1 a b ∧ (Set.Ioo (a 0) (b 0)).Nonempty :=
  ⟨fun _ ↦ 0, fun _ ↦ Real.pi,
    isTorusIntervalFamily_singleton le_rfl Real.pi_pos (by linarith [Real.pi_pos]),
    Set.nonempty_Ioo.mpr Real.pi_pos⟩

/-- Non-degenerate negative witness: the $2\pi$-periodic extension of the indicator of
$\{\pi / (n + 2) \mid n \in \mathbb{N}\}$ is measurable and coordinatewise $2\pi$-periodic, yet
does not lie in $BV_H(T^1)$. -/
theorem not_mem_bvH_periodic_harmonic_spikes :
    ∃ f : (Fin 1 → ℝ) → ℝ, IsTorusFunction f ∧ f ∉ BVH 1 := by
  classical
  let S : Set ℝ := Set.range (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 2))
  let g : ℝ → ℝ := fun u ↦ if ∃ k : ℤ, u - (k : ℝ) * (2 * Real.pi) ∈ S then 1 else 0
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ g (x 0)
  have hS_cnt : S.Countable := Set.countable_range _
  have hg_meas : Measurable g := by
    have hset : {u : ℝ | ∃ k : ℤ, u - (k : ℝ) * (2 * Real.pi) ∈ S} =
        ⋃ k : ℤ, (fun u : ℝ ↦ u - (k : ℝ) * (2 * Real.pi)) ⁻¹' S := by
      ext u; simp [Set.mem_iUnion]
    have hmeas_set :
        MeasurableSet {u : ℝ | ∃ k : ℤ, u - (k : ℝ) * (2 * Real.pi) ∈ S} := by
      rw [hset]
      refine MeasurableSet.iUnion fun k ↦ ?_
      exact hS_cnt.measurableSet.preimage (measurable_id.sub_const _)
    exact Measurable.ite hmeas_set measurable_const measurable_const
  have hf_meas : Measurable f := hg_meas.comp (measurable_pi_apply 0)
  have hf_per : IsCoordPeriodic f := by
    intro i x
    fin_cases i
    dsimp [f, g]
    rw [Function.update_self]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      convert hk using 1
      push_cast
      ring
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      convert hk using 1
      push_cast
      ring
  refine ⟨f, ⟨hf_meas, hf_per⟩, fun hf_bv ↦ ?_⟩
  change f ∈ BVMulti (d := 1) (fun _ ↦ harmonicSeq) at hf_bv
  rw [mem_bvMulti_iff_forall_nonempty] at hf_bv
  have hV_lt : indexSetVariation (fun _ ↦ harmonicSeq) ({0} : Finset (Fin 1)) f < ⊤ :=
    hf_bv {0} (Finset.singleton_nonempty 0)
  let V : ℝ := (indexSetVariation (fun _ ↦ harmonicSeq) ({0} : Finset (Fin 1)) f).toReal
  have hharm : ∃ M : ℕ, V + 1 < ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) := by
    by_contra hcon
    push Not at hcon
    have hsum : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) :=
      summable_of_sum_range_le (fun _ ↦ by positivity) hcon
    have hnot : ¬ Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) := by
      intro hs
      have hs' : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
        simpa [Nat.cast_add, Nat.cast_one] using hs
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hs')
    exact hnot hsum
  rcases hharm with ⟨M, hM⟩
  let aPt : ℕ → ℝ := fun m ↦ (Real.pi / ((m : ℝ) + 3) + Real.pi / ((m : ℝ) + 2)) / 2
  let bPt : ℕ → ℝ := fun m ↦ Real.pi / ((m : ℝ) + 2)
  have ha_lt_b : ∀ m : ℕ, aPt m < bPt m := fun m ↦ by
    have hlt : Real.pi / ((m : ℝ) + 3) < Real.pi / ((m : ℝ) + 2) :=
      div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    dsimp [aPt, bPt]; linarith
  have hb_succ_lt_a : ∀ m : ℕ, bPt (m + 1) < aPt m := fun m ↦ by
    have hlt : Real.pi / ((m : ℝ) + 3) < Real.pi / ((m : ℝ) + 2) :=
      div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    dsimp [aPt, bPt]
    have hEq : (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 3 := by push_cast; ring
    rw [hEq]
    linarith
  let aF : Fin M → ℝ := fun m ↦ aPt m.val
  let bF : Fin M → ℝ := fun m ↦ bPt m.val
  have hfam : IsTorusIntervalFamily M aF bF := by
    refine ⟨fun m ↦ ⟨by dsimp [aF, aPt]; positivity, ha_lt_b m.val, ?_⟩, ?_⟩
    · dsimp [bF, bPt]
      have h1 : Real.pi / ((m.val : ℝ) + 2) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      linarith [Real.pi_pos]
    · intro i j hij
      rw [Set.disjoint_left]
      intro u hui huj
      simp only [Set.mem_Ioo, aF, bF] at hui huj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have hle : bPt j.val ≤ aPt i.val := by
          have hb_mono : bPt j.val ≤ bPt (i.val + 1) := by
            dsimp [bPt]
            exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
              (by exact_mod_cast (by omega : i.val + 1 + 2 ≤ j.val + 2))
          exact hb_mono.trans (hb_succ_lt_a i.val).le
        linarith [hui.1, huj.2]
      · have hle : bPt i.val ≤ aPt j.val := by
          have hb_mono : bPt i.val ≤ bPt (j.val + 1) := by
            dsimp [bPt]
            exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
              (by exact_mod_cast (by omega : j.val + 1 + 2 ≤ i.val + 2))
          exact hb_mono.trans (hb_succ_lt_a j.val).le
        linarith [huj.1, hui.2]
  have hf_b : ∀ m : ℕ, f (fun _ ↦ bPt m) = 1 := fun m ↦ by
    simp only [f, g, bPt]
    exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨0, by simp [S]⟩))
  have ha_not_mem : ∀ m : ℕ, ¬ ∃ k : ℤ, aPt m - (k : ℝ) * (2 * Real.pi) ∈ S := by
    intro m ⟨k, hk⟩
    rcases hk with ⟨n, hn⟩
    have ha_pos : 0 < aPt m := by dsimp [aPt]; positivity
    have ha_lt_pi : aPt m < Real.pi := by
      have hb_lt : bPt m < Real.pi :=
        div_lt_self Real.pi_pos (by linarith : (1 : ℝ) < (m : ℝ) + 2)
      exact (ha_lt_b m).trans hb_lt
    have hS_pos : 0 < Real.pi / ((n : ℝ) + 2) := by positivity
    have hS_lt_pi : Real.pi / ((n : ℝ) + 2) < Real.pi :=
      div_lt_self Real.pi_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hk_neg | hk_pos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have : Real.pi < aPt m - (k : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
        linarith [hn, hS_lt_pi]
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have : aPt m - (k : ℝ) * (2 * Real.pi) < 0 := by nlinarith [Real.pi_pos]
        linarith [hn, hS_pos]
    subst hk0
    simp only [Int.cast_zero, zero_mul, sub_zero] at hn
    have hlt_left : Real.pi / ((m : ℝ) + 3) < aPt m := by
      have hlt : Real.pi / ((m : ℝ) + 3) < Real.pi / ((m : ℝ) + 2) :=
        div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
      dsimp [aPt]; linarith
    have hlt_right : aPt m < Real.pi / ((m : ℝ) + 2) := ha_lt_b m
    rw [← hn] at hlt_left hlt_right
    have h1 : (n : ℝ) + 2 < (m : ℝ) + 3 :=
      (div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)).mp hlt_left
    have h2 : (m : ℝ) + 2 < (n : ℝ) + 2 :=
      (div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)).mp hlt_right
    have hn_gt : m < n := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ))
    have hn_lt : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
    omega
  have hf_a : ∀ m : ℕ, f (fun _ ↦ aPt m) = 0 := fun m ↦ by
    simp only [f, g]
    exact ite_eq_right_iff.mpr (fun h ↦ False.elim (ha_not_mem m h))
  have hsum_le := variationFiniteSum_le_indexSetVariation
    (fun _ : Fin 1 ↦ harmonicSeq) ({0} : Finset (Fin 1)) f
    (m := fun _ ↦ M) (a := fun _ ↦ aF) (b := fun _ ↦ bF)
    (fun _ ↦ hfam) (zero_mem_torusCube 1)
  have hfin_eval :
      variationFiniteSum (fun _ : Fin 1 ↦ harmonicSeq) ({0} : Finset (Fin 1)) f
        (fun _ ↦ M) (fun _ ↦ aF) (fun _ ↦ bF) 0 =
      ENNReal.ofReal (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1)) := by
    rw [variationFiniteSum_def]
    let emb : ℕ → (Fin 1 → ℕ) := fun m _ ↦ m
    have hbox : boxIndexFinset ({0} : Finset (Fin 1)) (fun _ ↦ M) =
        (Finset.range M).image emb := by
      ext g
      simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, _⟩
        refine ⟨g 0, h1 0 rfl, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨m, hm, rfl⟩
        exact ⟨fun j _ ↦ hm, fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩
    rw [hbox, Finset.sum_image]
    · rw [← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < M := Finset.mem_range.mp hm
        rw [Finset.prod_singleton, harmonicSeq_apply,
          mixedDiff_singleton, selectEndpoint_apply_of_lt _ _ hm_lt,
          selectEndpoint_apply_of_lt _ _ hm_lt]
        have hupb : Function.update (0 : Fin 1 → ℝ) 0 (bF ⟨m, hm_lt⟩) =
            fun _ ↦ bPt m := by
          ext i; fin_cases i; rfl
        have hupa : Function.update (0 : Fin 1 → ℝ) 0 (aF ⟨m, hm_lt⟩) =
            fun _ ↦ aPt m := by
          ext i; fin_cases i; rfl
        rw [hupb, hupa, hf_b m, hf_a m, sub_zero, abs_one, abs_of_pos (by positivity)]
        push_cast; rfl
      · intro m _; positivity
    · intro a _ b _ hab
      exact congrFun hab 0
  rw [hfin_eval] at hsum_le
  have hle_real : ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ≤ V := by
    have hV_eq : ENNReal.ofReal V =
        indexSetVariation (fun _ ↦ harmonicSeq) ({0} : Finset (Fin 1)) f :=
      ENNReal.ofReal_toReal hV_lt.ne
    rw [← hV_eq] at hsum_le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsum_le
  linarith

end LambdaVariation

end
end
