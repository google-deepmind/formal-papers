module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Euclidean Moment Curve and Point Configurations in General Position

This module defines the real moment curve $t \mapsto (t, t^2, \dots, t^d)$ in finite-dimensional
Euclidean space `EuclideanSpace ℝ (Fin d)` (`EuclideanSpace.momentCurve`) and the predicate of
affine general position (`EuclideanSpace.InGeneralPosition`) for arbitrary indexed point families in
`EuclideanSpace ℝ (Fin d)`.

Using Vandermonde determinants, we prove that any finite family of at most $d + 1$ points at
pairwise distinct real parameters along `EuclideanSpace.momentCurve d` is affinely independent over
$\mathbb{R}$, so injective parameterizations of the moment curve produce configurations in general
position. We establish invariance of general position under injective reindexing, equivalences,
translation, and nonzero real scaling, prove the arbitrary-$\eta$ Baire perturbation theorem for
finite point configurations in `EuclideanSpace ℝ (Fin d)`, and derive disjointness and uniform
positive Euclidean separation for affine spans and convex hulls of disjoint subsets of cardinality
at most $k + 1$ in `EuclideanSpace ℝ (Fin (2 * k + 1))`.

## Main declarations

- `EuclideanSpace.momentCurve`, `EuclideanSpace.momentCurve_def`,
  `EuclideanSpace.momentCurve_apply`, `EuclideanSpace.momentCurve_zero`:
  the real moment curve $t \mapsto (t, t^2, \dots, t^d)$ in `EuclideanSpace ℝ (Fin d)` and its
  coordinate API.
- `EuclideanSpace.momentCurve_apply_mem_Icc`, `EuclideanSpace.continuous_momentCurve`,
  `EuclideanSpace.momentCurve_injective`, `EuclideanSpace.momentCurve_injective_iff`:
  unit-interval coordinate bounds, continuity, and exact positive-dimension injectivity ($0 < d$) of
  `EuclideanSpace.momentCurve d`.
- `EuclideanSpace.affineIndependent_momentCurve`,
  `EuclideanSpace.affineIndependent_momentCurve_of_card_le`:
  affine independence of distinct points along `EuclideanSpace.momentCurve d` via Vandermonde
  determinants.
- `EuclideanSpace.InGeneralPosition`, `EuclideanSpace.inGeneralPosition_def`,
  `EuclideanSpace.inGeneralPosition_iff`, `EuclideanSpace.InGeneralPosition.affineIndependent`,
  `EuclideanSpace.InGeneralPosition.affineIndependent_of_card_le`:
  affine general position of indexed point families in `EuclideanSpace ℝ (Fin d)`.
- `EuclideanSpace.InGeneralPosition.comp_injective`,
  `EuclideanSpace.inGeneralPosition_comp_equiv_iff`,
  `EuclideanSpace.InGeneralPosition.injective`,
  `EuclideanSpace.InGeneralPosition.add_smul`,
  `EuclideanSpace.InGeneralPosition.sub_const`:
  reindexing invariance, positive-dimension injectivity, and affine-scaling invariance.
- `EuclideanSpace.inGeneralPosition_momentCurve`,
  `EuclideanSpace.inGeneralPosition_momentCurve_id`,
  `EuclideanSpace.not_inGeneralPosition_const`,
  `EuclideanSpace.exists_inGeneralPosition_fin_two`,
  `EuclideanSpace.exists_not_inGeneralPosition_fin_two`:
  moment-curve realizations and nontrivial positive and negative general-position witnesses.
- `EuclideanSpace.exists_inGeneralPosition_dist_lt`:
  arbitrary-$\eta$ perturbation of any finite point configuration in `EuclideanSpace ℝ (Fin d)` into
  general position.
- `EuclideanSpace.InGeneralPosition.disjoint_affineSpan_of_disjoint`,
  `EuclideanSpace.InGeneralPosition.disjoint_convexHull_of_disjoint`,
  `EuclideanSpace.InGeneralPosition.exists_pos_forall_le_norm_sub_convexHull`:
  disjointness and uniform positive Euclidean separation of $(k + 1)$-simplices in
  `EuclideanSpace ℝ (Fin (2 * k + 1))`.

## References

* Olga Frolkina, *Most Cantor sets in $\mathbb R^N$ are in general position with respect to all
  projections*, arXiv:2104.10495 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanSpace

open Set

section MomentCurve

/-- The real moment curve $\gamma_d : \mathbb{R} \to \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`
sending $t \in \mathbb{R}$ to the vector with $j$-th coordinate $t^{j + 1}$ for
$j \in \mathrm{Fin}\,d$. -/
noncomputable def momentCurve (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ t ^ (j.val + 1)

/-- Unfolding identity for `EuclideanSpace.momentCurve d t` via `WithLp.toLp`. -/
lemma momentCurve_def (d : ℕ) (t : ℝ) :
    momentCurve d t = WithLp.toLp 2 fun j : Fin d ↦ t ^ (j.val + 1) :=
  rfl

/-- Coordinate evaluation of `EuclideanSpace.momentCurve d t` at index $j \in \mathrm{Fin}\,d$. -/
@[simp, grind =]
lemma momentCurve_apply (d : ℕ) (t : ℝ) (j : Fin d) :
    momentCurve d t j = t ^ (j.val + 1) :=
  rfl

/-- At parameter $t = 0$, `EuclideanSpace.momentCurve d 0` is the zero vector in
`EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
lemma momentCurve_zero (d : ℕ) :
    momentCurve d 0 = 0 := by
  ext j
  simp

/-- For $t \in [0, 1]$ and $j \in \mathrm{Fin}\,d$, the $j$-th coordinate of
`EuclideanSpace.momentCurve d t` lies in $[0, 1]$. -/
lemma momentCurve_apply_mem_Icc {d : ℕ} {t : ℝ} (ht : t ∈ Icc 0 1) (j : Fin d) :
    momentCurve d t j ∈ Icc 0 1 :=
  ⟨pow_nonneg ht.1 _, pow_le_one₀ ht.1 ht.2⟩

/-- For every dimension $d \in \mathbb{N}$, the moment curve `EuclideanSpace.momentCurve d` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_momentCurve (d : ℕ) :
    Continuous (momentCurve d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ by simpa using continuous_pow (j.val + 1))

/-- In positive dimension $d > 0$, `EuclideanSpace.momentCurve d` is injective. -/
theorem momentCurve_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (momentCurve d) := by
  intro s t hst
  have h0 := congr_fun (congr_arg WithLp.ofLp hst) ⟨0, hd⟩
  simpa using h0

/-- For $d \in \mathbb{N}$, `EuclideanSpace.momentCurve d` is injective if and only if $0 < d$. -/
theorem momentCurve_injective_iff {d : ℕ} :
    Function.Injective (momentCurve d) ↔ 0 < d := by
  refine ⟨fun hinj ↦ Nat.pos_of_ne_zero fun hd ↦ ?_, momentCurve_injective⟩
  subst hd
  have h01 : momentCurve 0 0 = momentCurve 0 1 := by
    ext j
    exact j.elim0
  exact zero_ne_one (hinj h01)

/-- Any $d + 1$ points on `EuclideanSpace.momentCurve d` with pairwise distinct real parameters are
affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_momentCurve {d : ℕ} {t : Fin (d + 1) → ℝ}
    (ht : Function.Injective t) :
    AffineIndependent ℝ (fun a : Fin (d + 1) ↦ momentCurve d (t a)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hcomb
  have hv : Matrix.vecMul w (Matrix.vandermonde t) = 0 := by
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde] using hw
    · have hj := congr_fun (congr_arg WithLp.ofLp hcomb) j
      simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde,
        Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw
          (0 : EuclideanSpace ℝ (Fin d)),
        Finset.weightedVSubOfPoint_apply] using hj
  have hdet : (Matrix.vandermonde t).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr ht
  exact fun a ↦ congr_fun (Matrix.eq_zero_of_vecMul_eq_zero hdet hv) a

private def extendFinParams {m : ℕ} (f : Fin m → ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  if h : j.val < m then f ⟨j.val, h⟩ else (∑ l : Fin m, |f l|) + (j.val + 1 : ℝ)

private lemma apply_lt_sum_abs_add_succ {m : ℕ} (f : Fin m → ℝ) (a : Fin m) (b : ℕ) :
    f a < (∑ l : Fin m, |f l|) + (b + 1 : ℝ) := by
  have hle : f a ≤ ∑ l : Fin m, |f l| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun l : Fin m ↦ |f l|) (fun l _ ↦ abs_nonneg (f l))
        (Finset.mem_univ a))
  have hpos : (0 : ℝ) < (b + 1 : ℝ) := by positivity
  linarith

private lemma injective_extendFinParams {m n : ℕ} {f : Fin m → ℝ} (hf : Function.Injective f) :
    Function.Injective (extendFinParams f n) := by
  intro i j hij
  simp only [extendFinParams] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (Fin.mk.inj (hf hij))
  · exact absurd hij (apply_lt_sum_abs_add_succ f ⟨i.val, hi⟩ j.val).ne
  · exact absurd hij.symm (apply_lt_sum_abs_add_succ f ⟨j.val, hj⟩ i.val).ne
  · have heq : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective heq)

private lemma extendFinParams_castLE {m n : ℕ} (hmn : m ≤ n) (f : Fin m → ℝ) (i : Fin m) :
    extendFinParams f n (Fin.castLE hmn i) = f i := by
  simp [extendFinParams, i.isLt]

/-- Any finite family of at most $d + 1$ points on `EuclideanSpace.momentCurve d` with pairwise
distinct real parameters is affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_momentCurve_of_card_le {d : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ d + 1) {t : ι → ℝ} (ht : Function.Injective t) :
    AffineIndependent ℝ (fun i : ι ↦ momentCurve d (t i)) := by
  let e := Fintype.equivFin ι
  let g : Fin (d + 1) → ℝ := extendFinParams (t ∘ e.symm) (d + 1)
  have hg_inj : Function.Injective g := injective_extendFinParams (ht.comp e.symm.injective)
  have hfull := affineIndependent_momentCurve (d := d) hg_inj
  let emb : ι ↪ Fin (d + 1) :=
    ⟨fun i ↦ Fin.castLE hcard (e i), fun i j hij ↦ e.injective (Fin.castLE_injective hcard hij)⟩
  have hcomp :
      ((fun a : Fin (d + 1) ↦ momentCurve d (g a)) ∘ emb) =
        fun i : ι ↦ momentCurve d (t i) := by
    ext i k
    have hi : g (emb i) = t i := by
      have hemb : emb i = Fin.castLE hcard (e i) := rfl
      simp [g, hemb, extendFinParams_castLE]
    simp only [Function.comp_apply, hi]
  simpa only [hcomp] using hfull.comp_embedding emb

end MomentCurve

section GeneralPosition

/-- An indexed family of points $p : \iota \to \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)` is in
*general position* if every finite subset $s \subseteq \iota$ of cardinality at most $d + 1$ is
affinely independent over $\mathbb{R}$. -/
def InGeneralPosition {d : ℕ} {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : Finset ι, s.card ≤ d + 1 → AffineIndependent ℝ (fun i : s ↦ p i.val)

/-- Unfolding identity for `EuclideanSpace.InGeneralPosition p`. -/
lemma inGeneralPosition_def {d : ℕ} {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin d)) :
    InGeneralPosition p =
      (∀ s : Finset ι, s.card ≤ d + 1 → AffineIndependent ℝ (fun i : s ↦ p i.val)) :=
  rfl

/-- Characterization of `EuclideanSpace.InGeneralPosition p` in terms of affine independence of
restrictions to finite subsets of cardinality at most $d + 1$. -/
@[simp, grind =]
theorem inGeneralPosition_iff {d : ℕ} {ι : Type*} {p : ι → EuclideanSpace ℝ (Fin d)} :
    InGeneralPosition p ↔
      ∀ s : Finset ι, s.card ≤ d + 1 → AffineIndependent ℝ (fun i : s ↦ p i.val) :=
  Iff.rfl

/-- Any finite subset $s \subseteq \iota$ of cardinality at most $d + 1$ of a point family in
general position in `EuclideanSpace ℝ (Fin d)` is affinely independent over $\mathbb{R}$. -/
theorem InGeneralPosition.affineIndependent {d : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) {s : Finset ι}
    (hs : s.card ≤ d + 1) :
    AffineIndependent ℝ (fun i : s ↦ p i.val) :=
  hp s hs

/-- Any finite family of at most $d + 1$ points in general position in `EuclideanSpace ℝ (Fin d)` is
affinely independent over $\mathbb{R}$. -/
theorem InGeneralPosition.affineIndependent_of_card_le {d : ℕ} {ι : Type*} [Fintype ι]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (hcard : Fintype.card ι ≤ d + 1) :
    AffineIndependent ℝ p := by
  let emb : ι ↪ (Finset.univ : Finset ι) :=
    ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ _ h ↦ Subtype.mk.inj h⟩
  exact (hp Finset.univ (by simpa using hcard)).comp_embedding emb

/-- General position in `EuclideanSpace ℝ (Fin d)` is preserved under precomposition with any
injective reindexing map $f : \iota' \to \iota$. -/
theorem InGeneralPosition.comp_injective {d : ℕ} {ι ι' : Type*}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) {f : ι' → ι}
    (hf : Function.Injective f) :
    InGeneralPosition (p ∘ f) := by
  intro s hs
  let s' : Finset ι := s.map ⟨f, hf⟩
  have hs' : s'.card ≤ d + 1 := by simpa [s'] using hs
  let emb : s ↪ s' :=
    ⟨fun i ↦ ⟨f i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩,
      fun i₁ i₂ h ↦ Subtype.ext (hf (Subtype.mk.inj h))⟩
  exact (hp s' hs').comp_embedding emb

/-- General position in `EuclideanSpace ℝ (Fin d)` is invariant under precomposition with an
equivalence $e : \iota' \simeq \iota$. -/
theorem inGeneralPosition_comp_equiv_iff {d : ℕ} {ι ι' : Type*} (e : ι' ≃ ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} :
    InGeneralPosition (p ∘ e) ↔ InGeneralPosition p :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- In positive dimension $d > 0$, any point family $p : \iota \to \mathbb{R}^d$ in general position
is injective. -/
theorem InGeneralPosition.injective {d : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (hd : 0 < d) :
    Function.Injective p := by
  classical
  intro i₁ i₂ heq
  by_contra hne
  let s : Finset ι := {i₁, i₂}
  have hs : s.card ≤ d + 1 := by
    rw [Finset.card_pair hne]
    omega
  have hinj := (hp s hs).injective
  have hsub : (⟨i₁, Finset.mem_insert_self i₁ {i₂}⟩ : s) =
      ⟨i₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)⟩ := hinj heq
  exact hne (Subtype.mk.inj hsub)

/-- General position in `EuclideanSpace ℝ (Fin d)` is preserved under translation by $v_0$ and
scaling by any nonzero real scalar $c \ne 0$. -/
theorem InGeneralPosition.add_smul {d : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (v₀ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    InGeneralPosition (fun i ↦ v₀ + c • p i) := by
  intro s hs
  have hsmul : AffineIndependent ℝ (Units.mk0 c hc • fun i : s ↦ p i.val) := (hp s hs).smul
  exact hsmul.vadd

/-- General position in `EuclideanSpace ℝ (Fin d)` is preserved under subtracting a constant vector
$v_0$. -/
theorem InGeneralPosition.sub_const {d : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    InGeneralPosition (fun i ↦ p i - v₀) := by
  simpa [sub_eq_neg_add] using hp.add_smul (-v₀) one_ne_zero

/-- Any family of points on `EuclideanSpace.momentCurve d` with pairwise distinct real parameters is
in general position in `EuclideanSpace ℝ (Fin d)`. -/
theorem inGeneralPosition_momentCurve {d : ℕ} {ι : Type*} {t : ι → ℝ}
    (ht : Function.Injective t) :
    InGeneralPosition (fun i : ι ↦ momentCurve d (t i)) := by
  intro s hs
  have hcard : Fintype.card s ≤ d + 1 := by simpa using hs
  exact affineIndependent_momentCurve_of_card_le hcard (ht.comp Subtype.val_injective)

/-- The continuum-indexed moment curve `EuclideanSpace.momentCurve d` is in general position in
`EuclideanSpace ℝ (Fin d)`. -/
theorem inGeneralPosition_momentCurve_id (d : ℕ) :
    InGeneralPosition (momentCurve d) :=
  inGeneralPosition_momentCurve Function.injective_id

/-- In positive dimension $d > 0$, no constant point family on a nontrivial index type $\iota$ is in
general position in `EuclideanSpace ℝ (Fin d)`. -/
theorem not_inGeneralPosition_const {d : ℕ} (hd : 0 < d) {ι : Type*} [Nontrivial ι]
    (v : EuclideanSpace ℝ (Fin d)) :
    ¬ InGeneralPosition (fun _ : ι ↦ v) := by
  intro hp
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne ι
  exact hne (hp.injective hd rfl)

/-- For every dimension $d \in \mathbb{N}$, there exists a point configuration on the nontrivial
index type `Fin 2` in `EuclideanSpace ℝ (Fin d)` that is in general position. -/
theorem exists_inGeneralPosition_fin_two (d : ℕ) :
    ∃ p : Fin 2 → EuclideanSpace ℝ (Fin d), InGeneralPosition p :=
  ⟨fun i ↦ momentCurve d i.val,
    inGeneralPosition_momentCurve (Nat.cast_injective.comp Fin.val_injective)⟩

/-- In positive dimension $d > 0$, there exists a point configuration on the nontrivial index type
`Fin 2` in `EuclideanSpace ℝ (Fin d)` that is not in general position. -/
theorem exists_not_inGeneralPosition_fin_two {d : ℕ} (hd : 0 < d) :
    ∃ p : Fin 2 → EuclideanSpace ℝ (Fin d), ¬ InGeneralPosition p :=
  ⟨fun _ ↦ 0, not_inGeneralPosition_const hd 0⟩

private lemma dense_compl_affineSubspace {d : ℕ}
    (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (hs : Module.finrank ℝ s.direction < d) :
    Dense ((s : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hxs : x ∈ s := interior_subset hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have htop : s.direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · simp [hv]
    · have hc : 0 < r / (2 * ‖v‖) := by positivity
      let t : ℝ := r / (2 * ‖v‖)
      have hmem : t • v +ᵥ x ∈ (s : Set (EuclideanSpace ℝ (Fin d))) := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, vadd_eq_add, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hc]
        have hdiv : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by
          have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
          field_simp
        rw [hdiv]
        linarith
      have htv : t • v ∈ s.direction := by
        have := AffineSubspace.vsub_mem_direction hmem hxs
        simpa using this
      have ht_ne : t ≠ 0 := ne_of_gt hc
      simpa [ht_ne] using s.direction.smul_mem t⁻¹ htv
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hs
  exact lt_irrefl d hs

private lemma inGeneralPosition_snoc_of_notMem_affineSpan {d m : ℕ}
    {q₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hq₀ : InGeneralPosition q₀)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ s : Finset (Fin m), s.card ≤ d →
      y ∉ affineSpan ℝ (q₀ '' (s : Set (Fin m)))) :
    InGeneralPosition (Fin.snoc q₀ y) := by
  let q : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc q₀ y
  have hq_last : q (Fin.last m) = y := by simp [q]
  have hq_castSucc : ∀ i : Fin m, q i.castSucc = q₀ i := fun i ↦ by simp [q]
  have hq_castPred : ∀ (j : Fin (m + 1)) (hj : j ≠ Fin.last m), q j = q₀ (j.castPred hj) :=
    fun j hj ↦ (congr_arg q (Fin.castSucc_castPred j hj).symm).trans (hq_castSucc _)
  intro s hs
  let s₀ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.castSucc ∈ s)
  have hmem_s₀ : ∀ i : Fin m, i ∈ s₀ ↔ i.castSucc ∈ s := fun i ↦ Finset.mem_filter_univ i
  by_cases hlast : Fin.last m ∈ s
  · have hs_eq : s = insert (Fin.last m) (s₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [hlast]
      · simp [hmem_s₀]
    have hs₀_card : s₀.card ≤ d := by
      have hcard_eq : s.card = s₀.card + 1 := by
        rw [hs_eq, Finset.card_insert_of_notMem, Finset.card_map]
        simp
      omega
    have hy_notMem : y ∉ affineSpan ℝ (q₀ '' (s₀ : Set (Fin m))) := hy s₀ hs₀_card
    have hq₀_aff : AffineIndependent ℝ (fun i : s₀ ↦ q₀ i.val) :=
      hq₀ s₀ (hs₀_card.trans (Nat.le_succ d))
    let f_sub : {x : s // x ≠ ⟨Fin.last m, hlast⟩} ≃ s₀ :=
      { toFun := fun x ↦
          ⟨x.val.val.castPred (fun h ↦ x.property (Subtype.ext h)), by
            rw [hmem_s₀, Fin.castSucc_castPred]
            exact x.val.property⟩
        invFun := fun i ↦
          ⟨⟨i.val.castSucc, (hmem_s₀ i.val).mp i.property⟩,
            fun h ↦ Fin.castSucc_ne_last i.val (Subtype.mk.inj h)⟩
        left_inv := fun x ↦ by
          ext1
          ext1
          exact Fin.castSucc_castPred x.val.val (fun h ↦ x.property (Subtype.ext h))
        right_inv := fun i ↦ by
          ext1
          exact Fin.castPred_castSucc }
    have hcomp : (fun x : {x : s // x ≠ ⟨Fin.last m, hlast⟩} ↦ q x.val.val) =
        (fun i : s₀ ↦ q₀ i.val) ∘ f_sub := by
      funext x
      exact hq_castPred x.val.val (fun h ↦ x.property (Subtype.ext h))
    have hsub_aff : AffineIndependent ℝ
        (fun x : {x : s // x ≠ ⟨Fin.last m, hlast⟩} ↦ q x.val.val) := by
      rw [hcomp, affineIndependent_equiv f_sub]
      exact hq₀_aff
    have hspan_eq :
        (fun i : s ↦ q i.val) '' {x : s | x ≠ ⟨Fin.last m, hlast⟩} =
          q₀ '' (s₀ : Set (Fin m)) := by
      ext z
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(f_sub ⟨x, hx⟩).val, (f_sub ⟨x, hx⟩).property,
          (hq_castPred x.val (fun h ↦ hx (Subtype.ext h))).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(f_sub.symm ⟨i, hi⟩).val, (f_sub.symm ⟨i, hi⟩).property, hq_castSucc i⟩
    have hy_notMem' : q (⟨Fin.last m, hlast⟩ : s).val ∉
        affineSpan ℝ ((fun i : s ↦ q i.val) '' {x : s | x ≠ ⟨Fin.last m, hlast⟩}) := by
      rw [hspan_eq]
      simpa only [hq_last] using hy_notMem
    exact AffineIndependent.affineIndependent_of_notMem_span
      (V := EuclideanSpace ℝ (Fin d)) hsub_aff hy_notMem'
  · have hs₀_card : s₀.card ≤ d + 1 := by
      have hsub : s₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ = s := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [hlast]
        · simp [hmem_s₀]
      rw [← hsub, Finset.card_map] at hs
      exact hs
    let emb : s ↪ s₀ :=
      ⟨fun j ↦ ⟨j.val.castPred (fun h ↦ hlast (h ▸ j.property)), by
          rw [hmem_s₀, Fin.castSucc_castPred]
          exact j.property⟩,
        fun j₁ j₂ h ↦ Subtype.ext (Fin.castPred_inj.mp (Subtype.mk.inj h))⟩
    have hcomp : ((fun i : s₀ ↦ q₀ i.val) ∘ emb) = fun j : s ↦ q j.val := by
      funext j
      exact (hq_castPred j.val (fun h ↦ hlast (h ▸ j.property))).symm
    simpa only [hcomp] using (hq₀ s₀ hs₀_card).comp_embedding emb

private lemma exists_inGeneralPosition_fin_dist_lt {d m : ℕ} (hd : 0 < d)
    (p₀ : Fin m → EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    ∃ p : Fin m → EuclideanSpace ℝ (Fin d),
      InGeneralPosition p ∧ ∀ i : Fin m, dist (p i) (p₀ i) < η := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun s _ ↦ ?_, fun i ↦ Fin.elim0 i⟩
    have hs : Subsingleton s := ⟨fun i ↦ Fin.elim0 i.val⟩
    exact affineIndependent_of_subsingleton ℝ _
  | succ m ih =>
    obtain ⟨q₀, hq₀_gp, hq₀_dist⟩ := ih (fun i : Fin m ↦ p₀ i.castSucc)
    let T : Set (Finset (Fin m)) := {s : Finset (Fin m) | s.card ≤ d}
    have h_open : ∀ s ∈ T,
        IsOpen ((affineSpan ℝ (q₀ '' (s : Set (Fin m))) :
          Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
      intro s _
      have : FiniteDimensional ℝ (affineSpan ℝ (q₀ '' (s : Set (Fin m)))).direction :=
        finite_direction_affineSpan_of_finite ℝ (s.finite_toSet.image q₀)
      exact (affineSpan ℝ (q₀ '' (s : Set (Fin m)))).isClosed_of_finiteDimensional.isOpen_compl
    have h_dense : ∀ s ∈ T,
        Dense ((affineSpan ℝ (q₀ '' (s : Set (Fin m))) :
          Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
      intro s hs
      have hs_card : s.card ≤ d := hs
      refine dense_compl_affineSubspace _ ?_
      rw [direction_affineSpan]
      rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · rw [Finset.coe_empty, image_empty, vectorSpan_empty, finrank_bot]
        exact hd
      · have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        have hle := finrank_vectorSpan_range_le ℝ (fun i : s ↦ q₀ i.val) (n := s.card - 1)
          (by rw [Fintype.card_coe]; omega)
        have hrange : range (fun i : s ↦ q₀ i.val) = q₀ '' (s : Set (Fin m)) := by
          ext y
          simp
        rw [← hrange]
        omega
    have h_inter : Dense (⋂ s ∈ T, (affineSpan ℝ (q₀ '' (s : Set (Fin m))) :
        Set (EuclideanSpace ℝ (Fin d)))ᶜ) :=
      dense_biInter_of_isOpen h_open (Set.to_countable T) h_dense
    obtain ⟨y, hy_ball, hy_inter⟩ :=
      h_inter.inter_open_nonempty (Metric.ball (p₀ (Fin.last m)) η) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hη)
    refine ⟨Fin.snoc q₀ y,
      inGeneralPosition_snoc_of_notMem_affineSpan hq₀_gp fun s hs ↦ mem_iInter₂.mp hy_inter s hs,
      fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
    · simpa only [Fin.snoc_last] using Metric.mem_ball.mp hy_ball
    · simpa only [Fin.snoc_castSucc] using hq₀_dist i

/-- Every finite family of points $p_0 : \iota \to \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)` can
be perturbed within distance $\eta > 0$ to a point family $p : \iota \to \mathbb{R}^d$ in general
position. -/
theorem exists_inGeneralPosition_dist_lt {d : ℕ} {ι : Type*} [Finite ι]
    (p₀ : ι → EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    ∃ p : ι → EuclideanSpace ℝ (Fin d),
      InGeneralPosition p ∧ ∀ i : ι, dist (p i) (p₀ i) < η := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨p₀, fun s hs ↦ ?_, fun i ↦ by simpa using hη⟩
    have hcard : Fintype.card s ≤ 1 := by simpa using hs
    have hsub : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp hcard
    exact affineIndependent_of_subsingleton ℝ _
  · cases nonempty_fintype ι
    let e := Fintype.equivFin ι
    obtain ⟨q₀, hq₀_gp, hq₀_dist⟩ :=
      exists_inGeneralPosition_fin_dist_lt hd (p₀ ∘ e.symm) hη
    exact ⟨q₀ ∘ e, hq₀_gp.comp_injective e.injective, fun i ↦ by simpa using hq₀_dist (e i)⟩

/-- In `EuclideanSpace ℝ (Fin (2 * k + 1))`, if $p : \iota \to \mathbb{R}^{2k+1}$ is in general
position and $s, t \subseteq \iota$ are disjoint finite subsets each of cardinality at most $k + 1$,
then the affine spans of $p(s)$ and $p(t)$ are disjoint. -/
theorem InGeneralPosition.disjoint_affineSpan_of_disjoint {k : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin (2 * k + 1))} (hp : InGeneralPosition p)
    {s t : Finset ι} (hs : s.card ≤ k + 1) (ht : t.card ≤ k + 1) (hst : Disjoint s t) :
    Disjoint (affineSpan ℝ (p '' (s : Set ι)) : Set (EuclideanSpace ℝ (Fin (2 * k + 1))))
      (affineSpan ℝ (p '' (t : Set ι))) := by
  classical
  let u : Finset ι := s ∪ t
  have hu : u.card ≤ (2 * k + 1) + 1 := by
    calc u.card ≤ s.card + t.card := Finset.card_union_le s t
      _ ≤ (k + 1) + (k + 1) := Nat.add_le_add hs ht
      _ = (2 * k + 1) + 1 := by omega
  have haff : AffineIndependent ℝ (fun i : u ↦ p i.val) := hp u hu
  have himg : ∀ {w : Finset ι}, w ⊆ u →
      (fun i : u ↦ p i.val) '' {i : u | i.val ∈ w} = p '' (w : Set ι) := by
    intro w hwu
    ext x
    simp only [mem_image, Subtype.exists, mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun ⟨i, _, hiw, hpi⟩ ↦ ⟨i, hiw, hpi⟩, fun ⟨i, hiw, hpi⟩ ↦ ⟨i, hwu hiw, hiw, hpi⟩⟩
  have hdisj' : Disjoint {i : u | i.val ∈ s} {i : u | i.val ∈ t} :=
    Set.disjoint_left.mpr fun i his hit ↦ Finset.disjoint_left.mp hst his hit
  have hspan := haff.affineSpan_disjoint_of_disjoint hdisj'
  rwa [himg Finset.subset_union_left, himg Finset.subset_union_right] at hspan

/-- In `EuclideanSpace ℝ (Fin (2 * k + 1))`, if $p : \iota \to \mathbb{R}^{2k+1}$ is in general
position and $s, t \subseteq \iota$ are disjoint finite subsets each of cardinality at most $k + 1$,
then the convex hulls of $p(s)$ and $p(t)$ are disjoint. -/
theorem InGeneralPosition.disjoint_convexHull_of_disjoint {k : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin (2 * k + 1))} (hp : InGeneralPosition p)
    {s t : Finset ι} (hs : s.card ≤ k + 1) (ht : t.card ≤ k + 1) (hst : Disjoint s t) :
    Disjoint (convexHull ℝ (p '' (s : Set ι))) (convexHull ℝ (p '' (t : Set ι))) :=
  (hp.disjoint_affineSpan_of_disjoint hs ht hst).mono
    (convexHull_subset_affineSpan _) (convexHull_subset_affineSpan _)

/-- In `EuclideanSpace ℝ (Fin (2 * k + 1))`, if $p : \iota \to \mathbb{R}^{2k+1}$ is in general
position on a finite index type $\iota$, then there exists $\delta > 0$ such that for every pair of
disjoint subsets $s, t \subseteq \iota$ each of cardinality at most $k + 1$, every
$x \in \mathrm{conv}(p(s))$ and $y \in \mathrm{conv}(p(t))$ satisfy $\delta \le \|x - y\|$. -/
theorem InGeneralPosition.exists_pos_forall_le_norm_sub_convexHull {k : ℕ} {ι : Type*} [Finite ι]
    {p : ι → EuclideanSpace ℝ (Fin (2 * k + 1))} (hp : InGeneralPosition p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : Finset ι, s.card ≤ k + 1 → t.card ≤ k + 1 → Disjoint s t →
      ∀ x ∈ convexHull ℝ (p '' (s : Set ι)), ∀ y ∈ convexHull ℝ (p '' (t : Set ι)),
        δ ≤ ‖x - y‖ := by
  classical
  cases nonempty_fintype ι
  have hpair : ∀ q : Finset ι × Finset ι,
      ∃ δ : ℝ, 0 < δ ∧ (q.1.card ≤ k + 1 → q.2.card ≤ k + 1 → Disjoint q.1 q.2 →
        ∀ x ∈ convexHull ℝ (p '' (q.1 : Set ι)), ∀ y ∈ convexHull ℝ (p '' (q.2 : Set ι)),
          δ ≤ ‖x - y‖) := by
    intro ⟨s, t⟩
    by_cases hcond : s.card ≤ k + 1 ∧ t.card ≤ k + 1 ∧ Disjoint s t
    · rcases hcond with ⟨hs, ht, hst⟩
      have hKs : IsCompact (convexHull ℝ (p '' (s : Set ι))) :=
        (s.finite_toSet.image p).isCompact_convexHull ℝ
      have hKt : IsClosed (convexHull ℝ (p '' (t : Set ι))) :=
        ((t.finite_toSet.image p).isCompact_convexHull ℝ).isClosed
      have hdisj := hp.disjoint_convexHull_of_disjoint hs ht hst
      rcases (convexHull ℝ (p '' (s : Set ι))).eq_empty_or_nonempty with h_emp | hne_s
      · refine ⟨1, zero_lt_one, fun _ _ _ x hx ↦ ?_⟩
        rw [h_emp] at hx
        exact hx.elim
      · rcases (convexHull ℝ (p '' (t : Set ι))).eq_empty_or_nonempty with h_empt | hne_t
        · refine ⟨1, zero_lt_one, fun _ _ _ _ _ y hy ↦ ?_⟩
          rw [h_empt] at hy
          exact hy.elim
        · obtain ⟨x₀, hx₀, hmin⟩ :=
            hKs.exists_isMinOn hne_s
              (Metric.continuous_infDist_pt (convexHull ℝ (p '' (t : Set ι)))).continuousOn
          have hpos : 0 < Metric.infDist x₀ (convexHull ℝ (p '' (t : Set ι))) :=
            (hKt.notMem_iff_infDist_pos hne_t).mp (Set.disjoint_left.mp hdisj hx₀)
          refine ⟨Metric.infDist x₀ (convexHull ℝ (p '' (t : Set ι))), hpos,
            fun _ _ _ x hx y hy ↦ ?_⟩
          calc Metric.infDist x₀ (convexHull ℝ (p '' (t : Set ι))) ≤
                Metric.infDist x (convexHull ℝ (p '' (t : Set ι))) := hmin hx
            _ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
            _ = ‖x - y‖ := dist_eq_norm x y
    · refine ⟨1, zero_lt_one, fun hs ht hst ↦ (hcond ⟨hs, ht, hst⟩).elim⟩
  choose δ hδ_pos hδ_sep using hpair
  let S : Finset (Finset ι × Finset ι) := Finset.univ
  have hS : S.Nonempty := ⟨(∅, ∅), Finset.mem_univ _⟩
  refine ⟨S.inf' hS δ, (Finset.lt_inf'_iff hS).mpr fun q _ ↦ hδ_pos q,
    fun s t hs ht hst x hx y hy ↦ ?_⟩
  exact (Finset.inf'_le δ (Finset.mem_univ (s, t))).trans (hδ_sep (s, t) hs ht hst x hx y hy)

end GeneralPosition

end EuclideanSpace
