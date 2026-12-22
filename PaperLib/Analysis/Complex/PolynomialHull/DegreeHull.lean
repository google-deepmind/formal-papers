module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Degree-Bounded Polynomial, Geometric, and Oka Hulls

This module introduces the degree-$d$ polynomial hull (`Complex.polyHullDeg`), geometric
$d$-polynomial hull (`Complex.geomPolyHullDeg`), and Oka $d$-polynomial hull
(`Complex.okaPolyHullDeg`) on $\mathbb{C}^\iota$ for $d \in \mathbb{N} \cup \{\infty\}$ (`ℕ∞`),
together with finite polynomial convexity (`Complex.IsFinitelyPolynomiallyConvex`), the inclusion
hierarchy $\mathcal{P}^{\mathrm{Oka}}_d(K) \subseteq \mathcal{P}^g_d(K) \subseteq
\mathcal{P}_d(K)$, finite-set interpolation, and affine invariance.

## Main declarations

* `Complex.polyHullDeg`, `Complex.IsPolynomiallyConvexDeg`, `Complex.geomPolyHullDeg`,
  `Complex.IsGeomPolynomiallyConvexDeg`, `Complex.CurveTendsToInfinity`,
  `Complex.IsAlgebraicHypersurfaceCurve`, `Complex.okaPolyHullDeg`,
  `Complex.IsOkaPolynomiallyConvexDeg`, `Complex.IsFinitelyPolynomiallyConvex`:
  degree-bounded polynomial, geometric, and Oka hulls with `@[simp, grind =]` APIs.
* `Complex.polyHullDeg_top`, `Complex.okaPolyHullDeg_subset_geomPolyHullDeg`,
  `Complex.geomPolyHullDeg_subset_polyHullDeg`, `Complex.okaPolyHullDeg_subset_polyHullDeg`,
  `Complex.isPolynomiallyConvexDeg_of_finite_ncard_le`, `Complex.mem_polyHullDeg_image_affine`:
  monotonicity, antitonicity in degree, inclusion hierarchy, finite-set interpolation, and
  affine invariance.

## References

* Marko Slapar, *Polynomial convexity with degree bounds*, arXiv:2403.14529 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology

namespace Complex

/-! ### Section 1: Degree-Bounded Polynomial, Geometric, and Oka Hulls -/

section Definitions

variable {ι : Type*}

/-- The $d$-polynomial hull $\mathcal{P}_d(K)$ of $K \subseteq \mathbb{C}^\iota$: the points $z$
at which $|P(z)| \le c$ for every polynomial $P$ of total degree at most $d$ and every real bound
$c$ with $|P| \le c$ on $K$. -/
def polyHullDeg (d : ℕ∞) (K : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {z | ∀ (P : MvPolynomial ι ℂ), (P.totalDegree : ℕ∞) ≤ d → ∀ c : ℝ,
    (∀ w ∈ K, ‖eval w P‖ ≤ c) → ‖eval z P‖ ≤ c}

/-- Definitional unfolding of `Complex.polyHullDeg`. -/
theorem polyHullDeg_def (d : ℕ∞) (K : Set (ι → ℂ)) :
    polyHullDeg d K = {z | ∀ (P : MvPolynomial ι ℂ), (P.totalDegree : ℕ∞) ≤ d → ∀ c : ℝ,
      (∀ w ∈ K, ‖eval w P‖ ≤ c) → ‖eval z P‖ ≤ c} :=
  rfl

/-- Membership characterization for `Complex.polyHullDeg`. -/
@[simp, grind =]
theorem mem_polyHullDeg_iff {d : ℕ∞} {K : Set (ι → ℂ)} {z : ι → ℂ} :
    z ∈ polyHullDeg d K ↔ ∀ (P : MvPolynomial ι ℂ), (P.totalDegree : ℕ∞) ≤ d → ∀ c : ℝ,
      (∀ w ∈ K, ‖eval w P‖ ≤ c) → ‖eval z P‖ ≤ c :=
  Iff.rfl

/-- A set $K \subseteq \mathbb{C}^\iota$ is $d$-polynomially convex if
$\mathcal{P}_d(K) \subseteq K$. -/
def IsPolynomiallyConvexDeg (d : ℕ∞) (K : Set (ι → ℂ)) : Prop :=
  polyHullDeg d K ⊆ K

/-- Definitional unfolding of `Complex.IsPolynomiallyConvexDeg`. -/
theorem isPolynomiallyConvexDeg_def (d : ℕ∞) (K : Set (ι → ℂ)) :
    IsPolynomiallyConvexDeg d K = (polyHullDeg d K ⊆ K) :=
  rfl

/-- Equivalence characterization for `Complex.IsPolynomiallyConvexDeg`. -/
@[simp, grind =]
theorem isPolynomiallyConvexDeg_iff {d : ℕ∞} {K : Set (ι → ℂ)} :
    IsPolynomiallyConvexDeg d K ↔ polyHullDeg d K ⊆ K :=
  Iff.rfl

/-- A set $K \subseteq \mathbb{C}^\iota$ is finitely polynomially convex if there exists
$d \in \mathbb{N}$ such that $K$ is $d$-polynomially convex. -/
def IsFinitelyPolynomiallyConvex (K : Set (ι → ℂ)) : Prop :=
  ∃ d : ℕ, IsPolynomiallyConvexDeg (d : ℕ∞) K

/-- Definitional unfolding of `Complex.IsFinitelyPolynomiallyConvex`. -/
theorem isFinitelyPolynomiallyConvex_def (K : Set (ι → ℂ)) :
    IsFinitelyPolynomiallyConvex K = ∃ d : ℕ, IsPolynomiallyConvexDeg (d : ℕ∞) K :=
  rfl

/-- Equivalence characterization for `Complex.IsFinitelyPolynomiallyConvex`. -/
@[simp, grind =]
theorem isFinitelyPolynomiallyConvex_iff {K : Set (ι → ℂ)} :
    IsFinitelyPolynomiallyConvex K ↔ ∃ d : ℕ, IsPolynomiallyConvexDeg (d : ℕ∞) K :=
  Iff.rfl

/-- The geometric $d$-polynomial hull $\mathcal{P}^g_d(K)$: points $z_0$ such that for every
polynomial $P$ of total degree at most $d$ vanishing at $z_0$, $\{P = r\} \cap K \neq \emptyset$
for some $r \ge 0$. -/
def geomPolyHullDeg (d : ℕ∞) (K : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {z₀ | ∀ (P : MvPolynomial ι ℂ), (P.totalDegree : ℕ∞) ≤ d → eval z₀ P = 0 →
    ∃ r : ℝ, 0 ≤ r ∧ ({z | eval z P = (r : ℂ)} ∩ K).Nonempty}

/-- Definitional unfolding of `Complex.geomPolyHullDeg`. -/
theorem geomPolyHullDeg_def (d : ℕ∞) (K : Set (ι → ℂ)) :
    geomPolyHullDeg d K = {z₀ | ∀ (P : MvPolynomial ι ℂ), (P.totalDegree : ℕ∞) ≤ d →
      eval z₀ P = 0 → ∃ r : ℝ, 0 ≤ r ∧ ({z | eval z P = (r : ℂ)} ∩ K).Nonempty} :=
  rfl

/-- Membership characterization for `Complex.geomPolyHullDeg`. -/
@[simp, grind =]
theorem mem_geomPolyHullDeg_iff {d : ℕ∞} {K : Set (ι → ℂ)} {z₀ : ι → ℂ} :
    z₀ ∈ geomPolyHullDeg d K ↔ ∀ (P : MvPolynomial ι ℂ), (P.totalDegree : ℕ∞) ≤ d →
      eval z₀ P = 0 → ∃ r : ℝ, 0 ≤ r ∧ ({z | eval z P = (r : ℂ)} ∩ K).Nonempty :=
  Iff.rfl

/-- A set $K \subseteq \mathbb{C}^\iota$ is geometrically $d$-polynomially convex if
$\mathcal{P}^g_d(K) \subseteq K$. -/
def IsGeomPolynomiallyConvexDeg (d : ℕ∞) (K : Set (ι → ℂ)) : Prop :=
  geomPolyHullDeg d K ⊆ K

/-- Definitional unfolding of `Complex.IsGeomPolynomiallyConvexDeg`. -/
theorem isGeomPolynomiallyConvexDeg_def (d : ℕ∞) (K : Set (ι → ℂ)) :
    IsGeomPolynomiallyConvexDeg d K = (geomPolyHullDeg d K ⊆ K) :=
  rfl

/-- Equivalence characterization for `Complex.IsGeomPolynomiallyConvexDeg`. -/
@[simp, grind =]
theorem isGeomPolynomiallyConvexDeg_iff {d : ℕ∞} {K : Set (ι → ℂ)} :
    IsGeomPolynomiallyConvexDeg d K ↔ geomPolyHullDeg d K ⊆ K :=
  Iff.rfl

/-- A family of subsets $H_t \subseteq \mathbb{C}^\iota$ ($t \ge s$) tends to infinity if for
every $R \in \mathbb{R}$ there exists $T \ge s$ such that every $z \in H_t$ ($t \ge T$) satisfies
$R < \|z\|$. Note that empty sets $H_t = \emptyset$ satisfy the condition vacuously. -/
def CurveTendsToInfinity [Fintype ι] (H : ℝ → Set (ι → ℂ)) (s : ℝ) : Prop :=
  ∀ R : ℝ, ∃ T ≥ s, ∀ t ≥ T, ∀ z ∈ H t, R < ‖z‖

/-- Definitional unfolding of `Complex.CurveTendsToInfinity`. -/
theorem curveTendsToInfinity_def [Fintype ι] (H : ℝ → Set (ι → ℂ)) (s : ℝ) :
    CurveTendsToInfinity H s = ∀ R : ℝ, ∃ T ≥ s, ∀ t ≥ T, ∀ z ∈ H t, R < ‖z‖ :=
  rfl

/-- Equivalence characterization for `Complex.CurveTendsToInfinity`. -/
@[simp, grind =]
theorem curveTendsToInfinity_iff [Fintype ι] {H : ℝ → Set (ι → ℂ)} {s : ℝ} :
    CurveTendsToInfinity H s ↔ ∀ R : ℝ, ∃ T ≥ s, ∀ t ≥ T, ∀ z ∈ H t, R < ‖z‖ :=
  Iff.rfl

/-- A continuous family $F : [s, \infty) \times \mathbb{C}^\iota \to \mathbb{C}$ whose slices
$F(t, \cdot)$ are polynomial evaluations of total degree at most $d$. -/
def IsAlgebraicHypersurfaceCurve (d : ℕ∞) (s : ℝ) (F : ℝ → (ι → ℂ) → ℂ) : Prop :=
  ContinuousOn (fun p : ℝ × (ι → ℂ) ↦ F p.1 p.2) (Set.Ici s ×ˢ Set.univ) ∧
    ∀ t ≥ s, ∃ P : MvPolynomial ι ℂ, (P.totalDegree : ℕ∞) ≤ d ∧ F t = fun z ↦ eval z P

/-- Definitional unfolding of `Complex.IsAlgebraicHypersurfaceCurve`. -/
theorem isAlgebraicHypersurfaceCurve_def (d : ℕ∞) (s : ℝ) (F : ℝ → (ι → ℂ) → ℂ) :
    IsAlgebraicHypersurfaceCurve d s F =
      (ContinuousOn (fun p : ℝ × (ι → ℂ) ↦ F p.1 p.2) (Set.Ici s ×ˢ Set.univ) ∧
        ∀ t ≥ s, ∃ P : MvPolynomial ι ℂ, (P.totalDegree : ℕ∞) ≤ d ∧ F t = fun z ↦ eval z P) :=
  rfl

/-- Equivalence characterization for `Complex.IsAlgebraicHypersurfaceCurve`. -/
@[simp, grind =]
theorem isAlgebraicHypersurfaceCurve_iff {d : ℕ∞} {s : ℝ} {F : ℝ → (ι → ℂ) → ℂ} :
    IsAlgebraicHypersurfaceCurve d s F ↔
      ContinuousOn (fun p : ℝ × (ι → ℂ) ↦ F p.1 p.2) (Set.Ici s ×ˢ Set.univ) ∧
        ∀ t ≥ s, ∃ P : MvPolynomial ι ℂ, (P.totalDegree : ℕ∞) ≤ d ∧ F t = fun z ↦ eval z P :=
  Iff.rfl

/-- The Oka $d$-polynomial hull $\mathcal{P}^{\mathrm{Oka}}_d(K)$: points $z_0$ such that every
degree-$\le d$ curve of algebraic hypersurfaces tending to infinity with $z_0 \in H_s$ meets $K$ at
some $t \ge s$. -/
def okaPolyHullDeg [Fintype ι] (d : ℕ∞) (K : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {z₀ | ∀ (s : ℝ) (F : ℝ → (ι → ℂ) → ℂ),
    IsAlgebraicHypersurfaceCurve d s F → F s z₀ = 0 →
      CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) s →
        ∃ t ≥ s, ({z | F t z = 0} ∩ K).Nonempty}

/-- Definitional unfolding of `Complex.okaPolyHullDeg`. -/
theorem okaPolyHullDeg_def [Fintype ι] (d : ℕ∞) (K : Set (ι → ℂ)) :
    okaPolyHullDeg d K = {z₀ | ∀ (s : ℝ) (F : ℝ → (ι → ℂ) → ℂ),
      IsAlgebraicHypersurfaceCurve d s F → F s z₀ = 0 →
        CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) s →
          ∃ t ≥ s, ({z | F t z = 0} ∩ K).Nonempty} :=
  rfl

/-- Membership characterization for `Complex.okaPolyHullDeg`. -/
@[simp, grind =]
theorem mem_okaPolyHullDeg_iff [Fintype ι] {d : ℕ∞} {K : Set (ι → ℂ)} {z₀ : ι → ℂ} :
    z₀ ∈ okaPolyHullDeg d K ↔ ∀ (s : ℝ) (F : ℝ → (ι → ℂ) → ℂ),
      IsAlgebraicHypersurfaceCurve d s F → F s z₀ = 0 →
        CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) s →
          ∃ t ≥ s, ({z | F t z = 0} ∩ K).Nonempty :=
  Iff.rfl

/-- A set $K \subseteq \mathbb{C}^\iota$ is Oka $d$-polynomially convex if
$\mathcal{P}^{\mathrm{Oka}}_d(K) \subseteq K$. -/
def IsOkaPolynomiallyConvexDeg [Fintype ι] (d : ℕ∞) (K : Set (ι → ℂ)) : Prop :=
  okaPolyHullDeg d K ⊆ K

/-- Definitional unfolding of `Complex.IsOkaPolynomiallyConvexDeg`. -/
theorem isOkaPolynomiallyConvexDeg_def [Fintype ι] (d : ℕ∞) (K : Set (ι → ℂ)) :
    IsOkaPolynomiallyConvexDeg d K = (okaPolyHullDeg d K ⊆ K) :=
  rfl

/-- Equivalence characterization for `Complex.IsOkaPolynomiallyConvexDeg`. -/
@[simp, grind =]
theorem isOkaPolynomiallyConvexDeg_iff [Fintype ι] {d : ℕ∞} {K : Set (ι → ℂ)} :
    IsOkaPolynomiallyConvexDeg d K ↔ okaPolyHullDeg d K ⊆ K :=
  Iff.rfl

end Definitions

/-! ### Section 2: Basic Properties, Monotonicity, and Inclusion Hierarchy -/

section BasicProperties

variable {ι : Type*} {d d₁ d₂ : ℕ∞} {K L : Set (ι → ℂ)}

theorem subset_polyHullDeg (d : ℕ∞) (K : Set (ι → ℂ)) : K ⊆ polyHullDeg d K :=
  fun _ hz _ _ _ hc ↦ hc _ hz

theorem subset_geomPolyHullDeg (d : ℕ∞) (K : Set (ι → ℂ)) : K ⊆ geomPolyHullDeg d K :=
  fun z hz _ _ hPz ↦ ⟨0, le_rfl, z, by simpa using hPz, hz⟩

theorem subset_okaPolyHullDeg [Fintype ι] (d : ℕ∞) (K : Set (ι → ℂ)) : K ⊆ okaPolyHullDeg d K :=
  fun z hz s _ _ hFz _ ↦ ⟨s, le_rfl, z, hFz, hz⟩

theorem isPolynomiallyConvexDeg_iff_polyHullDeg_eq :
    IsPolynomiallyConvexDeg d K ↔ polyHullDeg d K = K :=
  ⟨fun h ↦ h.antisymm (subset_polyHullDeg d K), fun h ↦ h.subset⟩

theorem isGeomPolynomiallyConvexDeg_iff_geomPolyHullDeg_eq :
    IsGeomPolynomiallyConvexDeg d K ↔ geomPolyHullDeg d K = K :=
  ⟨fun h ↦ h.antisymm (subset_geomPolyHullDeg d K), fun h ↦ h.subset⟩

theorem isOkaPolynomiallyConvexDeg_iff_okaPolyHullDeg_eq [Fintype ι] :
    IsOkaPolynomiallyConvexDeg d K ↔ okaPolyHullDeg d K = K :=
  ⟨fun h ↦ h.antisymm (subset_okaPolyHullDeg d K), fun h ↦ h.subset⟩

@[gcongr]
theorem polyHullDeg_mono (d : ℕ∞) (h : K ⊆ L) : polyHullDeg d K ⊆ polyHullDeg d L :=
  fun _ hz P hP c hc ↦ hz P hP c fun w hw ↦ hc w (h hw)

@[gcongr]
theorem geomPolyHullDeg_mono (d : ℕ∞) (h : K ⊆ L) : geomPolyHullDeg d K ⊆ geomPolyHullDeg d L :=
  fun _ hz P hP hPz ↦
    let ⟨r, hr, w, hwP, hwK⟩ := hz P hP hPz
    ⟨r, hr, w, hwP, h hwK⟩

@[gcongr]
theorem okaPolyHullDeg_mono [Fintype ι] (d : ℕ∞) (h : K ⊆ L) :
    okaPolyHullDeg d K ⊆ okaPolyHullDeg d L :=
  fun _ hz s F hF hFz hinf ↦
    let ⟨t, ht, w, hwF, hwK⟩ := hz s F hF hFz hinf
    ⟨t, ht, w, hwF, h hwK⟩

theorem polyHullDeg_anti (h : d₁ ≤ d₂) (K : Set (ι → ℂ)) : polyHullDeg d₂ K ⊆ polyHullDeg d₁ K :=
  fun _ hz P hP ↦ hz P (hP.trans h)

theorem geomPolyHullDeg_anti (h : d₁ ≤ d₂) (K : Set (ι → ℂ)) :
    geomPolyHullDeg d₂ K ⊆ geomPolyHullDeg d₁ K :=
  fun _ hz P hP ↦ hz P (hP.trans h)

theorem isAlgebraicHypersurfaceCurve_mono {s : ℝ} {F : ℝ → (ι → ℂ) → ℂ} (h : d₁ ≤ d₂)
    (hF : IsAlgebraicHypersurfaceCurve d₁ s F) : IsAlgebraicHypersurfaceCurve d₂ s F :=
  ⟨hF.1, fun t ht ↦ let ⟨P, hP, hFt⟩ := hF.2 t ht; ⟨P, hP.trans h, hFt⟩⟩

theorem okaPolyHullDeg_anti [Fintype ι] (h : d₁ ≤ d₂) (K : Set (ι → ℂ)) :
    okaPolyHullDeg d₂ K ⊆ okaPolyHullDeg d₁ K :=
  fun _ hz s F hF ↦ hz s F (isAlgebraicHypersurfaceCurve_mono h hF)

@[simp]
theorem polyHullDeg_top (K : Set (ι → ℂ)) : polyHullDeg ⊤ K = TauCeti.polynomialHull K := by
  ext z
  simp [polyHullDeg, TauCeti.mem_polynomialHull_iff]

theorem isPolynomiallyConvexDeg_top_iff (K : Set (ι → ℂ)) :
    IsPolynomiallyConvexDeg ⊤ K ↔ TauCeti.IsPolynomiallyConvex K := by
  rw [isPolynomiallyConvexDeg_iff, polyHullDeg_top, TauCeti.isPolynomiallyConvex_iff]

@[simp]
theorem polyHullDeg_empty (d : ℕ∞) : polyHullDeg d (∅ : Set (ι → ℂ)) = ∅ :=
  eq_empty_of_forall_notMem fun z hz ↦ (hz 1 (by simp) 0 (by simp)).not_gt (by simp)

@[simp]
theorem geomPolyHullDeg_empty (d : ℕ∞) : geomPolyHullDeg d (∅ : Set (ι → ℂ)) = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ by
    obtain ⟨_, _, _, _, h⟩ := hz 0 (by simp) (by simp)
    exact h

@[simp]
theorem okaPolyHullDeg_empty [Fintype ι] (d : ℕ∞) : okaPolyHullDeg d (∅ : Set (ι → ℂ)) = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ by
    have hF : IsAlgebraicHypersurfaceCurve (ι := ι) d 0 (fun t _ ↦ (t : ℂ)) :=
      ⟨Continuous.continuousOn (Complex.continuous_ofReal.comp continuous_fst),
        fun t _ ↦ ⟨C (t : ℂ), by simp, by ext; simp⟩⟩
    have hinf : CurveTendsToInfinity (fun t ↦ {z : ι → ℂ | (t : ℂ) = 0}) 0 :=
      fun _ ↦ ⟨1, zero_le_one, fun t ht _ hmem ↦ by
        simp only [Set.mem_ofPred_eq, Complex.ofReal_eq_zero] at hmem
        linarith⟩
    obtain ⟨_, _, _, _, h⟩ := hz 0 (fun t _ ↦ (t : ℂ)) hF (by simp) hinf
    exact h

@[simp]
theorem polyHullDeg_idem (d : ℕ∞) (K : Set (ι → ℂ)) :
    polyHullDeg d (polyHullDeg d K) = polyHullDeg d K :=
  (subset_polyHullDeg d _).antisymm' fun _ hz P hP c hc ↦ hz P hP c fun _ hw ↦ hw P hP c hc

theorem polyHullDeg_insert_eq_of_mem {d : ℕ∞} {K : Set (ι → ℂ)} {w : ι → ℂ}
    (hw : w ∈ polyHullDeg d K) : polyHullDeg d (insert w K) = polyHullDeg d K :=
  Subset.antisymm
    (by rw [← polyHullDeg_idem d K]
        exact polyHullDeg_mono d (Set.insert_subset_iff.mpr ⟨hw, subset_polyHullDeg d K⟩))
    (polyHullDeg_mono d (Set.subset_insert w K))

theorem isPolynomiallyConvexDeg_zero_iff_empty (K : Set (ι → ℂ)) :
    IsPolynomiallyConvexDeg 0 K ↔ K = ∅ ∨ K = Set.univ := by
  constructor
  · intro h
    rcases K.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact Or.inl rfl
    · right
      refine Set.eq_univ_iff_forall.mpr fun z ↦ h fun P hP c hc ↦ ?_
      have hdeg : P.totalDegree = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hP)
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg] at hc ⊢
      simpa using hc w hw
  · rintro (rfl | rfl)
    · simp [IsPolynomiallyConvexDeg]
    · intro z _; trivial

theorem geomPolyHullDeg_subset_polyHullDeg (d : ℕ∞) (K : Set (ι → ℂ)) :
    geomPolyHullDeg d K ⊆ polyHullDeg d K := by
  intro z₀ hz₀ Q hQ c hc
  rcases K.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exfalso
    rw [geomPolyHullDeg_empty] at hz₀
    exact hz₀
  have hc0 : 0 ≤ c := (norm_nonneg (eval w₀ Q)).trans (hc w₀ hw₀)
  by_contra! hlt
  have hQz₀ : eval z₀ Q ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hlt
    linarith
  let P : MvPolynomial ι ℂ := C (eval z₀ Q)⁻¹ * Q - 1
  have hP_deg : (P.totalDegree : ℕ∞) ≤ d := by
    refine le_trans (Nat.cast_le.mpr ?_) hQ
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have hPz₀ : eval z₀ P = 0 := by simp [P, inv_mul_cancel₀ hQz₀]
  obtain ⟨r, hr0, z, hzP, hzK⟩ := hz₀ P hP_deg hPz₀
  have hQz : eval z Q = (1 + (r : ℂ)) * eval z₀ Q := by
    have h1 : (eval z₀ Q)⁻¹ * eval z Q - 1 = (r : ℂ) := by simpa [P] using hzP
    have h2 : (eval z₀ Q)⁻¹ * eval z Q = 1 + (r : ℂ) := by linear_combination h1
    calc eval z Q = eval z₀ Q * ((eval z₀ Q)⁻¹ * eval z Q) := by
            rw [← mul_assoc, mul_inv_cancel₀ hQz₀, one_mul]
      _ = (1 + (r : ℂ)) * eval z₀ Q := by rw [h2, mul_comm]
  have hnorm_ge : ‖eval z₀ Q‖ ≤ ‖eval z Q‖ := by
    rw [hQz, norm_mul]
    have h1r : (1 : ℝ) ≤ ‖(1 : ℂ) + (r : ℂ)‖ := by
      have : (1 + r : ℝ) ≤ ‖((1 + r : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      simpa using this.trans' (by linarith)
    exact le_mul_of_one_le_left (norm_nonneg _) h1r
  linarith [hc z hzK]

theorem okaPolyHullDeg_subset_geomPolyHullDeg [Fintype ι] (d : ℕ∞) (K : Set (ι → ℂ)) :
    okaPolyHullDeg d K ⊆ geomPolyHullDeg d K := by
  intro z₀ hz₀ P hP hPz₀
  rcases K.eq_empty_or_nonempty with rfl | _
  · exfalso
    rw [okaPolyHullDeg_empty] at hz₀
    exact hz₀
  let F : ℝ → (ι → ℂ) → ℂ := fun t z ↦ eval z P - (t : ℂ)
  have hcont_eval : Continuous (fun z : ι → ℂ ↦ eval z P) := MvPolynomial.continuous_eval P
  have hF : IsAlgebraicHypersurfaceCurve d 0 F := by
    refine ⟨((hcont_eval.comp continuous_snd).sub
      (Complex.continuous_ofReal.comp continuous_fst)).continuousOn, fun t _ ↦ ?_⟩
    refine ⟨P - C (t : ℂ), le_trans (Nat.cast_le.mpr ?_) hP, funext fun z ↦ by simp [F]⟩
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl (by simp))
  have hinf : CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) 0 := by
    intro R
    let R' : ℝ := max R 0
    have hcp : IsCompact (closedBall (0 : ι → ℂ) R') := isCompact_closedBall 0 R'
    obtain ⟨M, hM⟩ := hcp.bddAbove_image hcont_eval.norm.continuousOn
    refine ⟨max M 0 + 1, by positivity, fun t ht z hz ↦ ?_⟩
    have hPeq : eval z P = (t : ℂ) := sub_eq_zero.mp (by simpa [F] using hz)
    by_contra! hzR
    have hz_ball : z ∈ closedBall (0 : ι → ℂ) R' :=
      mem_closedBall_zero_iff.mpr (hzR.trans (le_max_left R 0))
    have hnormM : ‖eval z P‖ ≤ M := hM (mem_image_of_mem _ hz_ball)
    have ht_norm : ‖eval z P‖ = t := by
      rw [hPeq, Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right M 0])]
    linarith [le_max_left M 0]
  obtain ⟨t, ht0, z, hzF, hzK⟩ := hz₀ 0 F hF (by simp [F, hPz₀]) hinf
  exact ⟨t, ht0, z, sub_eq_zero.mp hzF, hzK⟩

theorem okaPolyHullDeg_subset_polyHullDeg [Fintype ι] (d : ℕ∞) (K : Set (ι → ℂ)) :
    okaPolyHullDeg d K ⊆ polyHullDeg d K :=
  (okaPolyHullDeg_subset_geomPolyHullDeg d K).trans (geomPolyHullDeg_subset_polyHullDeg d K)

theorem isPolynomiallyConvexDeg_of_finite_ncard_le {d : ℕ} {K : Set (ι → ℂ)}
    (hK : K.Finite) (hcard : K.ncard ≤ d) : IsPolynomiallyConvexDeg (d : ℕ∞) K := by
  classical
  intro z₀ hz₀
  by_contra hzK
  let s : Finset (ι → ℂ) := hK.toFinset
  have hs_card : s.card ≤ d := by rwa [← Set.ncard_coe_finset, hK.coe_toFinset]
  choose coord hcoord using fun w : {w // w ∈ s} ↦
    Function.ne_iff.mp (show z₀ ≠ w.val from fun heq ↦ hzK (heq ▸ hK.mem_toFinset.mp w.property))
  let P : MvPolynomial ι ℂ := ∏ w ∈ s.attach, (X (coord w) - C (w.val (coord w)))
  have hP_deg : P.totalDegree ≤ d := by
    have h1 : P.totalDegree ≤ ∑ w ∈ s.attach, (X (coord w) - C (w.val (coord w))).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    have h2 : ∑ w ∈ s.attach, (X (coord w) - C (w.val (coord w))).totalDegree ≤
        ∑ _w ∈ s.attach, 1 := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    have h3 : (∑ _w ∈ s.attach, 1) = s.card := by simp
    omega
  have hP_vanish : ∀ w ∈ K, ‖eval w P‖ ≤ 0 := fun w hw ↦ by
    have hws : w ∈ s := hK.mem_toFinset.mpr hw
    have hzero : eval w P = 0 := by
      simp only [P, map_prod, map_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_attach s ⟨w, hws⟩) (sub_self _)
    simp [hzero]
  have hPz₀_ne : eval z₀ P ≠ 0 := by
    simp only [P, map_prod, map_sub, eval_X, eval_C, Finset.prod_ne_zero_iff]
    intro w _
    exact sub_ne_zero.mpr (hcoord w)
  have hle := hz₀ P (Nat.cast_le.mpr hP_deg) 0 hP_vanish
  exact hPz₀_ne (norm_le_zero_iff.mp hle)

/-! ### Section 3: Affine Equivariance -/

private lemma totalDegree_aeval_le_of_le_one (P : MvPolynomial ι ℂ) (f : ι → MvPolynomial ι ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) : (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree
      ≤ ∑ i ∈ m.support, m i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ m.support, m i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hf i)
    _ = m.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

private lemma eval_aeval_eq (f : ι → MvPolynomial ι ℂ) (P : MvPolynomial ι ℂ) (w : ι → ℂ) :
    eval w (MvPolynomial.aeval f P) = eval (fun i ↦ eval w (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.aeval_X]

theorem mem_polyHullDeg_image_affine {d : ℕ∞} {K : Set (ι → ℂ)} {a : ℂ} (ha : a ≠ 0)
    (b : ι → ℂ) {z : ι → ℂ} :
    (fun i ↦ a * z i + b i) ∈ polyHullDeg d ((fun w i ↦ a * w i + b i) '' K) ↔
      z ∈ polyHullDeg d K := by
  constructor
  · intro hz P hP c hc
    let f : ι → MvPolynomial ι ℂ := fun i ↦ C a⁻¹ * (X i - C (b i))
    let P' : MvPolynomial ι ℂ := MvPolynomial.aeval f P
    have hf : ∀ i, (f i).totalDegree ≤ 1 := fun i ↦ by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    have hP'_deg : (P'.totalDegree : ℕ∞) ≤ d :=
      le_trans (Nat.cast_le.mpr (totalDegree_aeval_le_of_le_one P f hf)) hP
    have heval : ∀ w : ι → ℂ, eval (fun i ↦ a * w i + b i) P' = eval w P := fun w ↦ by
      dsimp [P']
      rw [eval_aeval_eq]
      have harg : (fun i ↦ eval (fun j ↦ a * w j + b j) (f i)) = w := by
        ext i; simp [f, ha]
      rw [harg]
    have hc' : ∀ y ∈ (fun w i ↦ a * w i + b i) '' K, ‖eval y P'‖ ≤ c := by
      rintro _ ⟨w, hwK, rfl⟩
      rw [heval w]
      exact hc w hwK
    have hres := hz P' hP'_deg c hc'
    rwa [heval z] at hres
  · intro hz P hP c hc
    let f : ι → MvPolynomial ι ℂ := fun i ↦ C a * X i + C (b i)
    let P' : MvPolynomial ι ℂ := MvPolynomial.aeval f P
    have hf : ∀ i, (f i).totalDegree ≤ 1 := fun i ↦ by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
    have hP'_deg : (P'.totalDegree : ℕ∞) ≤ d :=
      le_trans (Nat.cast_le.mpr (totalDegree_aeval_le_of_le_one P f hf)) hP
    have heval : ∀ w : ι → ℂ, eval w P' = eval (fun i ↦ a * w i + b i) P := fun w ↦ by
      dsimp [P']
      rw [eval_aeval_eq]
      have harg : (fun i ↦ eval w (f i)) = fun i ↦ a * w i + b i := by
        ext i; simp [f]
      rw [harg]
    have hres := hz P' hP'_deg c fun w hwK ↦ by
      rw [heval w]
      exact hc _ (mem_image_of_mem _ hwK)
    rwa [heval z] at hres

end BasicProperties

end Complex
