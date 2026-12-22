module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.LatticePolytope.IntegralEquiv

/-!
# Ehrhart Polynomials, Reflexive Polarity, Hibi's Boundary Formula, and CL-Polytopes

This module develops the Ehrhart polynomial predicate for subsets $P \subseteq \mathbb{R}^\iota$
linked to the canonical `PaperLib.LatticePolytope.ehrhartPoly`,
bridges `EuclideanSpace ℝ (Fin d)` polytopes to `LatticePolytope.ehrCount` via `WithLp.ofLp`,
relates upper one-sided polarity (`InnerProductSpace.oneSidedPolar`) to Batyrev lower polarity
(`AlgebraicGeometry.batyrevPolar`) on reflexive lattice polytopes, proves Hibi's interior and
boundary dilation lattice-point identities for reflexive polytopes, and introduces canonical-line
polytopes (`LatticePolytope.IsCLPolytope`) whose complex Ehrhart roots all have real part $-1/2$,
together with positive and negative reflexive witnesses.

## Main declarations

- `LatticePolytope.IsEhrhartPoly`, `LatticePolytope.poly_eq_of_eval_nat_pos`,
  `LatticePolytope.IsEhrhartPoly.eq_ehrhartPoly`, `LatticePolytope.isEhrhartPoly_ehrhartPoly`,
  `LatticePolytope.isEhrhartPoly_iff_eq_ehrhartPoly`, `LatticePolytope.IsEhrhartPoly.unique`,
  `LatticePolytope.IsEhrhartPoly.eq_of_forall_nat_eval_eq`,
  `LatticePolytope.IsEhrhartPoly.hasEhrhartRationalSeries`,
  `LatticePolytope.hasEhrhartRationalSeries_iff_exists_isEhrhartPoly`,
  `LatticePolytope.IsEhrhartPoly.eval_zero_eq_one`: Ehrhart polynomial predicate, identification
  with `PaperLib.LatticePolytope.ehrhartPoly`, uniqueness from positive integer evaluations, and
  equivalence with `HasEhrhartRationalSeries`.
- `LatticePolytope.mem_latticeSet_image_ofLp_iff`, `LatticePolytope.ehrCount_image_ofLp_eq`,
  `LatticePolytope.affineDim_image_ofLp_of_nonempty_interior`: Euclidean-to-coordinate-space bridges
  along `WithLp.ofLp`.
- `LatticePolytope.oneSidedPolar_eq_neg_batyrevPolar`,
  `LatticePolytope.oneSidedPolar_eq_batyrevPolar_of_neg_eq`,
  `LatticePolytope.isLatticePolytope_oneSidedPolar_of_isReflexivePolytope`,
  `LatticePolytope.isReflexivePolytope_oneSidedPolar`,
  `LatticePolytope.oneSidedPolar_oneSidedPolar_of_isReflexivePolytope`,
  `LatticePolytope.isReflexivePolytope_iff_oneSidedPolar`: upper one-sided polar duality for
  reflexive polytopes.
- `LatticePolytope.intToEuclidean_mem_smul_interior_iff`,
  `LatticePolytope.intToEuclidean_mem_smul_frontier_iff`,
  `LatticePolytope.frontierLatticeSet`, `LatticePolytope.frontierEhrCount`,
  `LatticePolytope.finite_frontierLatticeSet`,
  `LatticePolytope.frontierEhrCount_add_ehrCount_pred`,
  `LatticePolytope.frontierEhrCount_eq_ehrCount_sub`,
  `LatticePolytope.ehrCount_eq_one_add_sum_frontierEhrCount`: Hibi's interior-to-previous-dilation
  bijection and telescoping boundary lattice-point decomposition for reflexive polytopes.
- `LatticePolytope.canonicalLine`, `LatticePolytope.IsCLPolytope`,
  `LatticePolytope.IsCLPolytope.re_eq_neg_half_of_isEhrhartPoly`,
  `LatticePolytope.isCLPolytope_iff_forall_isEhrhartPoly`,
  `LatticePolytope.isCLPolytope_hypercubePolytope_one`,
  `LatticePolytope.not_isCLPolytope_mirrorSimplexPolytope_two`: the canonical line
  $\{z \in \mathbb{C} \mid \mathrm{Re}(z) = -1/2\}$, CL-polytopes, the positive $1$-dimensional
  hypercube witness, and the negative $2$-dimensional mirror Fermat simplex witness.

## References

* Akihiro Higashitani, Yumi Yamada, *The distribution of roots of Ehrhart polynomials for the
  dual of root polytopes of type C*, arXiv:2105.11677 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise Polynomial

namespace LatticePolytope

/-! ### Ehrhart polynomial predicate and Euclidean bridges -/

section EhrhartPoly

/-- Predicate stating that $p \in \mathbb{R}[X]$ is an Ehrhart polynomial for
$P \subseteq \mathbb{R}^\iota$: $\deg p \le \dim_{\mathrm{aff}}(P)$ and $\mathrm{ehr}_P(q) = p(q)$
for every $q \in \mathbb{N}$. -/
@[expose] def IsEhrhartPoly {ι : Type*} (P : Set (ι → ℝ)) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ affineDim P ∧ ∀ q : ℕ, (ehrCount P q : ℝ) = p.eval (q : ℝ)

/-- Definitional characterization of `LatticePolytope.IsEhrhartPoly`. -/
theorem isEhrhartPoly_def {ι : Type*} (P : Set (ι → ℝ)) (p : ℝ[X]) :
    IsEhrhartPoly P p =
      (p.natDegree ≤ affineDim P ∧ ∀ q : ℕ, (ehrCount P q : ℝ) = p.eval (q : ℝ)) := rfl

/-- Equivalence characterization of `LatticePolytope.IsEhrhartPoly`. -/
theorem isEhrhartPoly_iff {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]} :
    IsEhrhartPoly P p ↔
      p.natDegree ≤ affineDim P ∧ ∀ q : ℕ, (ehrCount P q : ℝ) = p.eval (q : ℝ) := Iff.rfl

/-- Two real polynomials agreeing at every positive integer $q \ge 1$ are equal. -/
theorem poly_eq_of_eval_nat_pos {p₁ p₂ : ℝ[X]}
    (h : ∀ q : ℕ, 1 ≤ q → p₁.eval (q : ℝ) = p₂.eval (q : ℝ)) : p₁ = p₂ := by
  refine Polynomial.eq_of_infinite_eval_eq p₁ p₂ <|
    (Set.infinite_range_of_injective (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
      fun a b hab ↦ Nat.succ_injective (Nat.cast_injective hab)).mono ?_
  rintro _ ⟨n, rfl⟩
  exact h (n + 1) (Nat.succ_pos n)

/-- Any subset $P \subseteq \mathbb{R}^\iota$ admitting an Ehrhart polynomial satisfies
`LatticePolytope.HasEhrhartRationalSeries`. -/
theorem IsEhrhartPoly.hasEhrhartRationalSeries {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : IsEhrhartPoly P p) : HasEhrhartRationalSeries P :=
  hasEhrhartRationalSeries_iff_exists_poly.mpr ⟨p, hp.1, hp.2⟩

/-- Every Ehrhart polynomial of $P$ equals the canonical `PaperLib.LatticePolytope.ehrhartPoly P`.
-/
theorem IsEhrhartPoly.eq_ehrhartPoly {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : IsEhrhartPoly P p) : p = PaperLib.LatticePolytope.ehrhartPoly P :=
  PaperLib.LatticePolytope.ehrhartPoly_unique hp.hasEhrhartRationalSeries
    fun q ↦ (hp.2 q).symm

/-- Whenever `HasEhrhartRationalSeries P` holds, `PaperLib.LatticePolytope.ehrhartPoly P` satisfies
`LatticePolytope.IsEhrhartPoly P`. -/
theorem isEhrhartPoly_ehrhartPoly {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) :
    IsEhrhartPoly P (PaperLib.LatticePolytope.ehrhartPoly P) :=
  ⟨PaperLib.LatticePolytope.natDegree_ehrhartPoly_le P,
    fun q ↦ (PaperLib.LatticePolytope.eval_ehrhartPoly hP q).symm⟩

/-- Characterization of `LatticePolytope.IsEhrhartPoly P p` via
`LatticePolytope.HasEhrhartRationalSeries P` and `PaperLib.LatticePolytope.ehrhartPoly P`. -/
theorem isEhrhartPoly_iff_eq_ehrhartPoly {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]} :
    IsEhrhartPoly P p ↔
      HasEhrhartRationalSeries P ∧ p = PaperLib.LatticePolytope.ehrhartPoly P :=
  ⟨fun hp ↦ ⟨hp.hasEhrhartRationalSeries, hp.eq_ehrhartPoly⟩,
    fun ⟨hrat, h⟩ ↦ h ▸ isEhrhartPoly_ehrhartPoly hrat⟩

/-- Any real polynomial agreeing with `ehrCount P` at every natural number equals every Ehrhart
polynomial of $P$. -/
theorem IsEhrhartPoly.eq_of_forall_nat_eval_eq {ι : Type*} {P : Set (ι → ℝ)} {p q : ℝ[X]}
    (hp : IsEhrhartPoly P p) (hq : ∀ n : ℕ, (ehrCount P n : ℝ) = q.eval (n : ℝ)) :
    p = q :=
  poly_eq_of_eval_nat_pos fun n _ ↦ (hp.2 n).symm.trans (hq n)

/-- Uniqueness of the Ehrhart polynomial of any subset $P \subseteq \mathbb{R}^\iota$. -/
theorem IsEhrhartPoly.unique {ι : Type*} {P : Set (ι → ℝ)} {p₁ p₂ : ℝ[X]}
    (hp₁ : IsEhrhartPoly P p₁) (hp₂ : IsEhrhartPoly P p₂) : p₁ = p₂ :=
  hp₁.eq_ehrhartPoly.trans hp₂.eq_ehrhartPoly.symm

/-- Equivalence between `LatticePolytope.HasEhrhartRationalSeries P` and existence of an Ehrhart
polynomial satisfying `LatticePolytope.IsEhrhartPoly P`. -/
theorem hasEhrhartRationalSeries_iff_exists_isEhrhartPoly {ι : Type*} {P : Set (ι → ℝ)} :
    HasEhrhartRationalSeries P ↔ ∃ p : ℝ[X], IsEhrhartPoly P p :=
  ⟨fun hrat ↦ ⟨PaperLib.LatticePolytope.ehrhartPoly P, isEhrhartPoly_ehrhartPoly hrat⟩,
    fun ⟨_, hp⟩ ↦ hp.hasEhrhartRationalSeries⟩

/-- For any nonempty subset $P \subseteq \mathbb{R}^\iota$, every Ehrhart polynomial $p$ of $P$
satisfies $p(0) = 1$. -/
theorem IsEhrhartPoly.eval_zero_eq_one {ι : Type*} {P : Set (ι → ℝ)} {p : ℝ[X]}
    (hp : IsEhrhartPoly P p) (hP : P.Nonempty) : p.eval 0 = 1 := by
  have h0 := hp.2 0
  rw [Nat.cast_zero, ehrCount_zero hP, Nat.cast_one] at h0
  exact h0.symm

/-- Bridge from `EuclideanSpace ℝ (Fin d)` to coordinate space `Fin d → ℝ`: an integer vector $z$
lies in `latticeSet (WithLp.ofLp '' P) q` iff `intToEuclidean d z ∈ (q : ℝ) • P`. -/
theorem mem_latticeSet_image_ofLp_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} {q : ℕ}
    {z : Fin d → ℤ} :
    z ∈ latticeSet (WithLp.ofLp '' P) q ↔
      AlgebraicGeometry.intToEuclidean d z ∈ (q : ℝ) • P := by
  rw [mem_latticeSet]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hqx⟩
    refine ⟨x, hx, ?_⟩
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply]
    exact congrFun hqx i
  · rintro ⟨x, hx, hqx⟩
    refine ⟨WithLp.ofLp x, ⟨x, hx, rfl⟩, funext fun i ↦ ?_⟩
    simpa [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hqx

/-- Bridge expressing `ehrCount (WithLp.ofLp '' P) q` as the cardinality of integer lattice points
whose Euclidean embedding lies in `(q : ℝ) • P`. -/
theorem ehrCount_image_ofLp_eq {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (q : ℕ) :
    ehrCount (WithLp.ofLp '' P) q =
      Set.ncard {z : Fin d → ℤ | AlgebraicGeometry.intToEuclidean d z ∈ (q : ℝ) • P} := by
  rw [ehrCount_def]
  congr 1
  ext z
  exact mem_latticeSet_image_ofLp_iff

/-- Any subset $P \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ with nonempty
interior satisfies $\dim_{\mathrm{aff}}(\mathrm{ofLp}(P)) = d$. -/
theorem affineDim_image_ofLp_of_nonempty_interior {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : (interior P).Nonempty) : affineDim (WithLp.ofLp '' P) = d := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have himg : WithLp.ofLp '' P = e '' P := rfl
  have hint : (interior (WithLp.ofLp '' P)).Nonempty := by
    rw [himg, ← e.image_interior]
    exact hP.image e
  rw [affineDim_eq_card_of_nonempty_interior hint, Fintype.card_fin]

private lemma isBounded_image_ofLp {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Bornology.IsBounded P) : Bornology.IsBounded (WithLp.ofLp '' P) := by
  obtain ⟨R, hR_pos, hR⟩ := hP.exists_pos_norm_le
  refine (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mpr ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
  intro i
  exact (PiLp.norm_apply_le x i).trans (hR x hx)

end EhrhartPoly

/-! ### One-sided polar duality and Hibi's interior/boundary theorem for reflexive polytopes -/

section ReflexiveHibi

/-- Comparison of `InnerProductSpace.oneSidedPolar` with `AlgebraicGeometry.batyrevPolar`:
$P^{\circ, \le 1} = -P^\circ$. -/
theorem oneSidedPolar_eq_neg_batyrevPolar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Set E) :
    InnerProductSpace.oneSidedPolar P = -(AlgebraicGeometry.batyrevPolar P) := by
  rw [AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar, neg_neg]

/-- For a centrally symmetric subset $P \subseteq E$ satisfying $-P = P$, the upper one-sided polar
`InnerProductSpace.oneSidedPolar P` coincides with `AlgebraicGeometry.batyrevPolar P`. -/
theorem oneSidedPolar_eq_batyrevPolar_of_neg_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (hP : -P = P) :
    InnerProductSpace.oneSidedPolar P = AlgebraicGeometry.batyrevPolar P := by
  rw [AlgebraicGeometry.batyrevPolar_eq_oneSidedPolar_neg, hP]

private lemma isLatticePolytope_neg {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsLatticePolytope P) :
    AlgebraicGeometry.IsLatticePolytope (-P) := by
  rcases AlgebraicGeometry.isLatticePolytope_iff.mp hP with ⟨S, rfl⟩
  refine AlgebraicGeometry.isLatticePolytope_iff.mpr ⟨S.map ⟨Neg.neg, neg_injective⟩, ?_⟩
  rw [AlgebraicGeometry.latticePolytope_def, AlgebraicGeometry.latticePolytope_def]
  let negLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := -LinearMap.id
  have hneg_set : ∀ A : Set (EuclideanSpace ℝ (Fin d)), -A = negLin '' A := fun A ↦ by
    ext y
    simp only [Set.mem_neg, Set.mem_image, LinearMap.neg_apply, LinearMap.id_apply, negLin]
    exact ⟨fun hy ↦ ⟨-y, hy, neg_neg y⟩, fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, neg_neg]⟩
  rw [hneg_set, negLin.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_image, Finset.coe_map, Function.Embedding.coeFn_mk, LinearMap.neg_apply,
    LinearMap.id_apply, negLin]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨-z, ⟨z, hz, rfl⟩, map_neg (AlgebraicGeometry.intToEuclidean d) z⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨AlgebraicGeometry.intToEuclidean d z, ⟨z, hz, rfl⟩,
      (map_neg (AlgebraicGeometry.intToEuclidean d) z).symm⟩

private lemma isLatticePolytope_neg_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    AlgebraicGeometry.IsLatticePolytope (-P) ↔ AlgebraicGeometry.IsLatticePolytope P :=
  ⟨fun h ↦ neg_neg P ▸ isLatticePolytope_neg h, isLatticePolytope_neg⟩

/-- If $P$ is a reflexive lattice polytope, then its upper one-sided polar
`InnerProductSpace.oneSidedPolar P` is a lattice polytope. -/
theorem isLatticePolytope_oneSidedPolar_of_isReflexivePolytope {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : AlgebraicGeometry.IsReflexivePolytope P) :
    AlgebraicGeometry.IsLatticePolytope (InnerProductSpace.oneSidedPolar P) := by
  rw [oneSidedPolar_eq_neg_batyrevPolar]
  exact isLatticePolytope_neg hP.isLatticePolytope_batyrevPolar

/-- Involutivity $(P^{\circ, \le 1})^{\circ, \le 1} = P$ of `InnerProductSpace.oneSidedPolar` on any
reflexive lattice polytope $P$. -/
theorem oneSidedPolar_oneSidedPolar_of_isReflexivePolytope {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : AlgebraicGeometry.IsReflexivePolytope P) :
    InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P :=
  InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
    hP.isClosed hP.convex hP.zero_mem

/-- Characterization of `AlgebraicGeometry.IsReflexivePolytope` in terms of the upper one-sided
polar `InnerProductSpace.oneSidedPolar`. -/
theorem isReflexivePolytope_iff_oneSidedPolar {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    AlgebraicGeometry.IsReflexivePolytope P ↔
      AlgebraicGeometry.IsLatticePolytope P ∧
        (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P ∧
        AlgebraicGeometry.IsLatticePolytope (InnerProductSpace.oneSidedPolar P) := by
  rw [AlgebraicGeometry.isReflexivePolytope_iff, oneSidedPolar_eq_neg_batyrevPolar,
    isLatticePolytope_neg_iff]

/-- If $P$ is a reflexive lattice polytope, then `InnerProductSpace.oneSidedPolar P` is also a
reflexive lattice polytope. -/
theorem isReflexivePolytope_oneSidedPolar {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsReflexivePolytope P) :
    AlgebraicGeometry.IsReflexivePolytope (InnerProductSpace.oneSidedPolar P) := by
  rw [isReflexivePolytope_iff_oneSidedPolar]
  refine ⟨isLatticePolytope_oneSidedPolar_of_isReflexivePolytope hP, ?_, ?_⟩
  · rw [oneSidedPolar_eq_neg_batyrevPolar]
    have hneg : -(AlgebraicGeometry.batyrevPolar P) =
        (Homeomorph.neg (EuclideanSpace ℝ (Fin d))) '' AlgebraicGeometry.batyrevPolar P := by
      ext y; simp
    rw [hneg, ← (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).image_interior]
    exact ⟨0, hP.zero_mem_interior_batyrevPolar, neg_zero⟩
  · rw [oneSidedPolar_oneSidedPolar_of_isReflexivePolytope hP]
    exact hP.isLatticePolytope

private lemma neg_one_lt_inner_of_mem_interior_of_mem_batyrevPolar
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Set E} {u y : E}
    (hu : u ∈ interior P) (hy : y ∈ AlgebraicGeometry.batyrevPolar P) :
    -1 < inner ℝ u y := by
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    let t : ℝ := r / (2 * ‖y‖)
    have ht : 0 < t := div_pos hr (by positivity)
    have hu'_mem : u - t • y ∈ P := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.le]
      have hcalc : t * ‖y‖ = r / 2 := by dsimp [t]; field_simp [hynorm.ne']
      exact hcalc ▸ half_lt_self hr
    have hle := AlgebraicGeometry.mem_batyrevPolar_iff.mp hy (u - t • y) hu'_mem
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < t * ‖y‖ ^ 2 := by positivity
    linarith

/-- **Hibi's Interior Lattice-Point Theorem**: for any reflexive lattice polytope
$P \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ and any integer $k \ge 1$, an
integral lattice point lies in $k \cdot \mathrm{int}(P)$ if and only if it lies in $(k - 1) P$. -/
theorem intToEuclidean_mem_smul_interior_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsReflexivePolytope P) {k : ℕ} (hk : 1 ≤ k) {z : Fin d → ℤ} :
    AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • interior P ↔
      AlgebraicGeometry.intToEuclidean d z ∈ ((k - 1 : ℕ) : ℝ) • P := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro hz
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.cast_one, one_smul] at hz
      have hz0 : z = 0 := hP.intToEuclidean_mem_interior_iff.mp hz
      subst hz0
      exact ⟨0, hP.zero_mem, by simp⟩
    · rcases hz with ⟨u, hu, hku⟩
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk1_pos.ne']
      obtain ⟨T, hT⟩ :=
        AlgebraicGeometry.isLatticePolytope_iff.mp hP.isLatticePolytope_batyrevPolar
      rw [← hP.batyrevPolar_batyrevPolar, hT,
        AlgebraicGeometry.mem_batyrevPolar_latticePolytope_iff]
      intro w hw
      have hw_pol : AlgebraicGeometry.intToEuclidean d w ∈ AlgebraicGeometry.batyrevPolar P :=
        hT ▸ AlgebraicGeometry.intToEuclidean_mem_latticePolytope hw
      have hgt : -1 < inner ℝ u (AlgebraicGeometry.intToEuclidean d w) :=
        neg_one_lt_inner_of_mem_interior_of_mem_batyrevPolar hu hw_pol
      have hkgt : -(k : ℝ) <
          inner ℝ (AlgebraicGeometry.intToEuclidean d z)
            (AlgebraicGeometry.intToEuclidean d w) := by
        rw [← hku, real_inner_smul_left]
        nlinarith
      rw [AlgebraicGeometry.inner_intToEuclidean] at hkgt
      have hint_gt : -(k : ℤ) < ∑ i : Fin d, z i * w i := by exact_mod_cast hkgt
      have hint_ge : -(k : ℤ) + 1 ≤ ∑ i : Fin d, z i * w i := Int.add_one_le_iff.mpr hint_gt
      have hreal_ge : -(((k - 1 : ℕ) : ℝ)) ≤
          inner ℝ (AlgebraicGeometry.intToEuclidean d w)
            (AlgebraicGeometry.intToEuclidean d z) := by
        rw [real_inner_comm, AlgebraicGeometry.inner_intToEuclidean]
        have hcast : ((-(k : ℤ) + 1 : ℤ) : ℝ) ≤ ((∑ i : Fin d, z i * w i : ℤ) : ℝ) := by
          exact_mod_cast hint_ge
        rw [Nat.cast_sub hk]
        push_cast at hcast ⊢
        linarith
      rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ hk1_pos]
      linarith
  · rintro ⟨x, hx, hkx⟩
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP.zero_mem_interior)
    let a : ℝ := 1 / (k : ℝ)
    let b : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
    have ha_pos : 0 < a := div_pos one_pos hk_pos
    have hb_nonneg : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hk_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, Nat.cast_sub hk]
      field_simp [hk_pos.ne']
      ring
    have hbx_int : b • x ∈ interior P := by
      refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨a * r, by positivity, ?_⟩)
      intro y hy
      let v := a⁻¹ • (y - b • x)
      have hv_mem : v ∈ P := by
        refine hball ?_
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact (inv_mul_lt_iff₀ ha_pos).mpr hy
      have hcomb : a • v + b • x = y := by
        dsimp [v]
        rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, sub_add_cancel]
      exact hcomb ▸ hP.convex hv_mem hx ha_pos.le hb_nonneg hab
    refine ⟨b • x, hbx_int, ?_⟩
    dsimp only at hkx ⊢
    rw [smul_smul, show (k : ℝ) * b = ((k - 1 : ℕ) : ℝ) by dsimp [b]; field_simp [hk_pos.ne'], hkx]

/-- **Hibi's Boundary Lattice-Point Characterization**: for any reflexive lattice polytope
$P \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ and any integer $k \ge 1$, an
integral lattice point lies on $k \cdot \partial P$ if and only if it lies in
$k P \setminus (k - 1)P$. -/
theorem intToEuclidean_mem_smul_frontier_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsReflexivePolytope P) {k : ℕ} (hk : 1 ≤ k) {z : Fin d → ℤ} :
    AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • frontier P ↔
      AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • P ∧
        AlgebraicGeometry.intToEuclidean d z ∉ ((k - 1 : ℕ) : ℝ) • P := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hP.isClosed.frontier_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hk0, Set.mem_sdiff,
    ← Set.mem_smul_set_iff_inv_smul_mem₀ hk0, ← Set.mem_smul_set_iff_inv_smul_mem₀ hk0,
    intToEuclidean_mem_smul_interior_iff hP hk]

/-- Integer lattice points lying on the dilated boundary $k \cdot \partial P$ of
$P \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$. -/
@[expose] def frontierLatticeSet {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Set (Fin d → ℤ) :=
  {z | AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • frontier P}

/-- Definitional characterization of `LatticePolytope.frontierLatticeSet`. -/
theorem frontierLatticeSet_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    frontierLatticeSet P k =
      {z | AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • frontier P} := rfl

/-- Membership criterion for `LatticePolytope.frontierLatticeSet`. -/
@[simp, grind =] theorem mem_frontierLatticeSet_iff {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ} {z : Fin d → ℤ} :
    z ∈ frontierLatticeSet P k ↔
      AlgebraicGeometry.intToEuclidean d z ∈ (k : ℝ) • frontier P := Iff.rfl

/-- Number of integer lattice points on the dilated boundary $k \cdot \partial P$. -/
@[expose]
noncomputable def frontierEhrCount {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℕ :=
  Set.ncard (frontierLatticeSet P k)

/-- Definitional characterization of `LatticePolytope.frontierEhrCount`. -/
theorem frontierEhrCount_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    frontierEhrCount P k = Set.ncard (frontierLatticeSet P k) := rfl

/-- For any bounded subset $P \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$,
`LatticePolytope.frontierLatticeSet P k` is finite for every $k \in \mathbb{N}$. -/
theorem finite_frontierLatticeSet_of_isBounded {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : Bornology.IsBounded P) (k : ℕ) : (frontierLatticeSet P k).Finite := by
  refine (finite_latticeSet_of_isBounded (isBounded_image_ofLp hP.closure) k).subset fun z hz ↦ ?_
  rw [mem_latticeSet_image_ofLp_iff]
  exact Set.smul_set_mono frontier_subset_closure hz

/-- For any reflexive lattice polytope $P$, `LatticePolytope.frontierLatticeSet P k` is finite for
every $k \in \mathbb{N}$. -/
theorem finite_frontierLatticeSet {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsReflexivePolytope P) (k : ℕ) : (frontierLatticeSet P k).Finite :=
  finite_frontierLatticeSet_of_isBounded hP.isBounded k

/-- Additive form of Hibi's boundary–interior identity for a reflexive polytope $P$ and $k \ge 1$:
$|k \partial P \cap \mathbb{Z}^d| + \mathrm{ehr}_P(k - 1) = \mathrm{ehr}_P(k)$. -/
theorem frontierEhrCount_add_ehrCount_pred {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsReflexivePolytope P) {k : ℕ} (hk : 1 ≤ k) :
    frontierEhrCount P k + ehrCount (WithLp.ofLp '' P) (k - 1) =
      ehrCount (WithLp.ofLp '' P) k := by
  have hdiff : frontierLatticeSet P k =
      latticeSet (WithLp.ofLp '' P) k \ latticeSet (WithLp.ofLp '' P) (k - 1) := by
    ext z
    rw [mem_frontierLatticeSet_iff, Set.mem_sdiff, mem_latticeSet_image_ofLp_iff,
      mem_latticeSet_image_ofLp_iff, intToEuclidean_mem_smul_frontier_iff hP hk]
  have hsub : latticeSet (WithLp.ofLp '' P) (k - 1) ⊆ latticeSet (WithLp.ofLp '' P) k := by
    intro z hz
    rw [mem_latticeSet_image_ofLp_iff] at hz ⊢
    exact Set.smul_set_mono interior_subset
      ((intToEuclidean_mem_smul_interior_iff hP hk).mpr hz)
  have hfin : (latticeSet (WithLp.ofLp '' P) k).Finite :=
    finite_latticeSet_of_isBounded (isBounded_image_ofLp hP.isBounded) k
  rw [frontierEhrCount_def, ehrCount_def, ehrCount_def, hdiff]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub hfin

/-- Subtractive form of Hibi's boundary–interior identity for a reflexive polytope $P$ and
$k \ge 1$: $|k \partial P \cap \mathbb{Z}^d| = \mathrm{ehr}_P(k) - \mathrm{ehr}_P(k - 1)$. -/
theorem frontierEhrCount_eq_ehrCount_sub {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsReflexivePolytope P) {k : ℕ} (hk : 1 ≤ k) :
    frontierEhrCount P k =
      ehrCount (WithLp.ofLp '' P) k - ehrCount (WithLp.ofLp '' P) (k - 1) := by
  rw [← frontierEhrCount_add_ehrCount_pred hP hk, Nat.add_sub_cancel]

/-- Telescoping boundary decomposition of the Ehrhart count of a reflexive polytope $P$: for every
$k \in \mathbb{N}$,
$\mathrm{ehr}_P(k) = 1 + \sum_{j=1}^{k} |j \partial P \cap \mathbb{Z}^d|$. -/
theorem ehrCount_eq_one_add_sum_frontierEhrCount {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : AlgebraicGeometry.IsReflexivePolytope P) (k : ℕ) :
    ehrCount (WithLp.ofLp '' P) k = 1 + ∑ j ∈ Finset.Icc 1 k, frontierEhrCount P j := by
  induction k with
  | zero =>
    have hne : (WithLp.ofLp '' P).Nonempty := ⟨WithLp.ofLp 0, 0, hP.zero_mem, rfl⟩
    rw [ehrCount_zero hne]; simp
  | succ m ih =>
    have hstep : frontierEhrCount P (m + 1) + ehrCount (WithLp.ofLp '' P) m =
        ehrCount (WithLp.ofLp '' P) (m + 1) :=
      frontierEhrCount_add_ehrCount_pred hP (Nat.succ_pos m)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← hstep, ih, hIcc, Finset.sum_insert (by simp)]
    omega

end ReflexiveHibi

/-! ### Canonical line and CL-polytopes -/

section CanonicalLine

/-- The canonical line $\{z \in \mathbb{C} \mid \mathrm{Re}(z) = -1/2\}$ in the complex plane. -/
@[expose] def canonicalLine : Set ℂ := {z : ℂ | z.re = -1 / 2}

/-- Definitional characterization of `LatticePolytope.canonicalLine`. -/
theorem canonicalLine_def : canonicalLine = {z : ℂ | z.re = -1 / 2} := rfl

/-- Membership criterion for `LatticePolytope.canonicalLine`. -/
@[simp, grind =] theorem mem_canonicalLine_iff {z : ℂ} :
    z ∈ canonicalLine ↔ z.re = -1 / 2 := Iff.rfl

/-- A reflexive lattice polytope
$P \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$ is a canonical-line polytope
(CL-polytope) if $P$ admits an Ehrhart polynomial all of whose complex roots lie on
`LatticePolytope.canonicalLine` ($\mathrm{Re}(z) = -1/2$). -/
@[expose] def IsCLPolytope {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  AlgebraicGeometry.IsReflexivePolytope P ∧
    ∃ p : ℝ[X], IsEhrhartPoly (WithLp.ofLp '' P) p ∧
      ∀ z : ℂ, (p.map Complex.ofRealHom).IsRoot z → z ∈ canonicalLine

/-- Definitional characterization of `LatticePolytope.IsCLPolytope`. -/
theorem isCLPolytope_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsCLPolytope P =
      (AlgebraicGeometry.IsReflexivePolytope P ∧
        ∃ p : ℝ[X], IsEhrhartPoly (WithLp.ofLp '' P) p ∧
          ∀ z : ℂ, (p.map Complex.ofRealHom).IsRoot z → z ∈ canonicalLine) := rfl

/-- Equivalence characterization of `LatticePolytope.IsCLPolytope`. -/
theorem isCLPolytope_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsCLPolytope P ↔
      AlgebraicGeometry.IsReflexivePolytope P ∧
        ∃ p : ℝ[X], IsEhrhartPoly (WithLp.ofLp '' P) p ∧
          ∀ z : ℂ, (p.map Complex.ofRealHom).IsRoot z → z ∈ canonicalLine := Iff.rfl

/-- Every CL-polytope is a reflexive lattice polytope. -/
theorem IsCLPolytope.isReflexivePolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsCLPolytope P) : AlgebraicGeometry.IsReflexivePolytope P := hP.1

/-- Every CL-polytope satisfies `LatticePolytope.HasEhrhartRationalSeries` on `WithLp.ofLp '' P`. -/
theorem IsCLPolytope.hasEhrhartRationalSeries {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsCLPolytope P) : HasEhrhartRationalSeries (WithLp.ofLp '' P) := by
  rcases hP.2 with ⟨_, hp, _⟩
  exact hp.hasEhrhartRationalSeries

/-- Every complex root of any Ehrhart polynomial $p$ of a CL-polytope $P$ has real part $-1/2$. -/
theorem IsCLPolytope.re_eq_neg_half_of_isEhrhartPoly {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsCLPolytope P) {p : ℝ[X]} (hp : IsEhrhartPoly (WithLp.ofLp '' P) p) {z : ℂ}
    (hz : (p.map Complex.ofRealHom).IsRoot z) : z.re = -1 / 2 := by
  rcases hP.2 with ⟨q, hq, hroots⟩
  rw [hp.unique hq] at hz
  exact mem_canonicalLine_iff.mp (hroots z hz)

/-- Characterization of `LatticePolytope.IsCLPolytope` in terms of
`LatticePolytope.HasEhrhartRationalSeries` and the roots of every Ehrhart polynomial of
`WithLp.ofLp '' P`. -/
theorem isCLPolytope_iff_forall_isEhrhartPoly {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsCLPolytope P ↔
      AlgebraicGeometry.IsReflexivePolytope P ∧
        HasEhrhartRationalSeries (WithLp.ofLp '' P) ∧
        ∀ p : ℝ[X], IsEhrhartPoly (WithLp.ofLp '' P) p →
          ∀ z : ℂ, (p.map Complex.ofRealHom).IsRoot z → z ∈ canonicalLine := by
  rw [isCLPolytope_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨q, hq, hroots⟩
    refine ⟨hq.hasEhrhartRationalSeries, fun p hp z hz ↦ ?_⟩
    rw [hp.unique hq] at hz
    exact hroots z hz
  · rintro ⟨hrat, hroots⟩
    obtain ⟨p, hp⟩ := hasEhrhartRationalSeries_iff_exists_isEhrhartPoly.mp hrat
    exact ⟨p, hp, hroots p hp⟩

end CanonicalLine

/-! ### Positive and negative CL-polytope witnesses -/

section Witnesses

/-- Ehrhart count of the $1$-dimensional reflexive hypercube $[-1, 1]$:
$\mathrm{ehr}_{\square_1}(q) = 2q + 1$ for every $q \in \mathbb{N}$. -/
theorem ehrCount_hypercubePolytope_one (q : ℕ) :
    ehrCount (WithLp.ofLp '' AlgebraicGeometry.hypercubePolytope 1) q = 2 * q + 1 := by
  rw [ehrCount_image_ofLp_eq]
  have hset : {z : Fin 1 → ℤ |
      AlgebraicGeometry.intToEuclidean 1 z ∈ (q : ℝ) • AlgebraicGeometry.hypercubePolytope 1} =
      (fun m : ℤ ↦ (fun _ : Fin 1 ↦ m)) '' (Finset.Icc (-(q : ℤ)) (q : ℤ) : Set ℤ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · intro hz
      refine ⟨z 0, ?_, funext fun i ↦ by fin_cases i; rfl⟩
      by_cases hq : q = 0
      · subst hq
        rcases hz with ⟨x, _, h0x⟩
        have hz0 : z 0 = 0 := by
          simpa [AlgebraicGeometry.intToEuclidean_apply] using
            (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0x).symm
        omega
      · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hqpos.ne',
          AlgebraicGeometry.mem_hypercubePolytope_iff] at hz
        have h0 := hz 0
        simp only [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
          Set.mem_Icc, inv_mul_eq_div, le_div_iff₀ hqpos, div_le_iff₀ hqpos, neg_one_mul,
          one_mul] at h0
        exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    · rintro ⟨m, ⟨hlo, hhi⟩, rfl⟩
      by_cases hq : q = 0
      · subst hq
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨0, (AlgebraicGeometry.isReflexivePolytope_hypercubePolytope (by decide)).zero_mem,
          by ext i; simp⟩
      · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hqpos.ne',
          AlgebraicGeometry.mem_hypercubePolytope_iff]
        intro i
        fin_cases i
        simp only [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
          Set.mem_Icc, inv_mul_eq_div, le_div_iff₀ hqpos, div_le_iff₀ hqpos, neg_one_mul, one_mul]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hinj : Function.Injective (fun m : ℤ ↦ (fun _ : Fin 1 ↦ m)) :=
    fun _ _ h ↦ congrFun h 0
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Int.card_Icc]
  omega

/-- The linear polynomial $2X + 1$ is the Ehrhart polynomial of the $1$-dimensional hypercube
`AlgebraicGeometry.hypercubePolytope 1`. -/
theorem isEhrhartPoly_hypercubePolytope_one :
    IsEhrhartPoly (WithLp.ofLp '' AlgebraicGeometry.hypercubePolytope 1)
      (2 * Polynomial.X + 1) := by
  have hdim : affineDim (WithLp.ofLp '' AlgebraicGeometry.hypercubePolytope 1) = 1 :=
    affineDim_image_ofLp_of_nonempty_interior
      ⟨0, AlgebraicGeometry.zero_mem_interior_hypercubePolytope 1⟩
  refine ⟨?_, fun q ↦ ?_⟩
  · rw [hdim]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_ofNat, zero_add]; exact Polynomial.natDegree_X_le)
    · exact Polynomial.natDegree_one.trans_le (Nat.zero_le 1)
  · rw [ehrCount_hypercubePolytope_one]
    simp [Nat.cast_add, Nat.cast_mul]

/-- Positive witness: the $1$-dimensional reflexive hypercube $[-1, 1]$ (`hypercubePolytope 1`) is
a CL-polytope, since its Ehrhart polynomial $2X + 1$ has sole complex root $-1/2 \in
\mathrm{canonicalLine}$. -/
theorem isCLPolytope_hypercubePolytope_one :
    IsCLPolytope (AlgebraicGeometry.hypercubePolytope 1) := by
  refine ⟨AlgebraicGeometry.isReflexivePolytope_hypercubePolytope (by decide),
    2 * Polynomial.X + 1, isEhrhartPoly_hypercubePolytope_one, fun z hz ↦ ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hz
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_ofNat,
    Polynomial.eval₂_X, Polynomial.eval₂_one] at hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.one_re, Complex.zero_re] at hre
  rw [mem_canonicalLine_iff]
  linarith

private lemma two_mul_sum_range_succ (N : ℕ) :
    2 * ∑ s ∈ Finset.range (N + 1), (s + 1) = (N + 1) * (N + 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Ehrhart count of the $2$-dimensional reflexive mirror Fermat simplex
$\Delta_{\mathbb{P}^2}^\vee$:
$\mathrm{ehr}_{\Delta_{\mathbb{P}^2}^\vee}(k) = (3k + 1)(3k + 2)/2$ for every $k \in \mathbb{N}$.
-/
theorem ehrCount_mirrorSimplexPolytope_two (k : ℕ) :
    ehrCount (WithLp.ofLp '' AlgebraicGeometry.mirrorSimplexPolytope 2) k =
      (3 * k + 1) * (3 * k + 2) / 2 := by
  classical
  rw [ehrCount_image_ofLp_eq]
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (3 * k + 1)).sigma fun s ↦ Finset.range (s + 1)
  let φ : (Σ _ : ℕ, ℕ) → (Fin 2 → ℤ) := fun p i ↦
    if i = 0 then (p.2 : ℤ) - (k : ℤ) else ((p.1 - p.2 : ℕ) : ℤ) - (k : ℤ)
  have hset : {z : Fin 2 → ℤ |
      AlgebraicGeometry.intToEuclidean 2 z ∈ (k : ℝ) • AlgebraicGeometry.mirrorSimplexPolytope 2} =
      φ '' (S : Set (Σ _ : ℕ, ℕ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_range, S]
    constructor
    · intro hz
      have hineq : -(k : ℤ) ≤ z 0 ∧ -(k : ℤ) ≤ z 1 ∧ z 0 + z 1 ≤ (k : ℤ) := by
        by_cases hk0 : k = 0
        · subst hk0
          rcases hz with ⟨x, _, h0x⟩
          have hz0 : z 0 = 0 := by
            simpa [AlgebraicGeometry.intToEuclidean_apply] using
              (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0x).symm
          have hz1 : z 1 = 0 := by
            simpa [AlgebraicGeometry.intToEuclidean_apply] using
              (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0x).symm
          omega
        · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          rw [Set.mem_smul_set_iff_inv_smul_mem₀ hkpos.ne',
            AlgebraicGeometry.mem_mirrorSimplexPolytope_iff (by decide)] at hz
          have h0 := hz.1 0
          have h1 := hz.1 1
          have hsum := hz.2
          rw [Fin.sum_univ_two] at hsum
          simp only [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply,
            inv_mul_eq_div, le_div_iff₀ hkpos, neg_one_mul] at h0 h1 hsum
          have hsum' : (z 0 : ℝ) + (z 1 : ℝ) ≤ (k : ℝ) := by
            rw [← add_div, div_le_iff₀ hkpos, one_mul] at hsum
            exact hsum
          exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast hsum'⟩
      let a : ℕ := (z 0 + (k : ℤ)).toNat
      let b : ℕ := (z 1 + (k : ℤ)).toNat
      have ha_eq : (a : ℤ) = z 0 + (k : ℤ) := Int.toNat_of_nonneg (by omega)
      have hb_eq : (b : ℤ) = z 1 + (k : ℤ) := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨a + b, a⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, funext fun i ↦ ?_⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, φ] <;> omega
    · rintro ⟨⟨s, a⟩, ⟨hs, ha⟩, rfl⟩
      dsimp only at hs ha
      by_cases hk0 : k = 0
      · subst hk0
        have hs0 : s = 0 := by omega
        have ha0 : a = 0 := by omega
        subst hs0 ha0
        exact ⟨0,
          (AlgebraicGeometry.isReflexivePolytope_mirrorSimplexPolytope (by decide)).zero_mem,
          by ext i; fin_cases i <;> simp [φ]⟩
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hkpos.ne',
          AlgebraicGeometry.mem_mirrorSimplexPolytope_iff (by decide)]
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i
          · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul,
              AlgebraicGeometry.intToEuclidean_apply, φ, ↓reduceIte, inv_mul_eq_div,
              le_div_iff₀ hkpos, neg_one_mul]
            exact_mod_cast (by omega : -(k : ℤ) ≤ (a : ℤ) - (k : ℤ))
          · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
              AlgebraicGeometry.intToEuclidean_apply, φ, one_ne_zero, ↓reduceIte, inv_mul_eq_div,
              le_div_iff₀ hkpos, neg_one_mul]
            exact_mod_cast (by omega : -(k : ℤ) ≤ ((s - a : ℕ) : ℤ) - (k : ℤ))
        · rw [Fin.sum_univ_two]
          simp only [PiLp.smul_apply, smul_eq_mul, AlgebraicGeometry.intToEuclidean_apply, φ,
            ↓reduceIte, one_ne_zero, inv_mul_eq_div, ← add_div, div_le_iff₀ hkpos, one_mul]
          have hsub : ((s - a : ℕ) : ℤ) = (s : ℤ) - (a : ℤ) := by omega
          exact_mod_cast (by omega : ((a : ℤ) - (k : ℤ)) + (((s - a : ℕ) : ℤ) - (k : ℤ)) ≤ (k : ℤ))
  have hinj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨s₁, a₁⟩ h₁ ⟨s₂, a₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, S] at h₁ h₂
    have h0 : (a₁ : ℤ) - (k : ℤ) = (a₂ : ℤ) - (k : ℤ) := congrFun heq 0
    have h1 : ((s₁ - a₁ : ℕ) : ℤ) - (k : ℤ) = ((s₂ - a₂ : ℕ) : ℤ) - (k : ℤ) := congrFun heq 1
    have ha_eq : a₁ = a₂ := by omega
    subst ha_eq
    have hs_eq : s₁ = s₂ := by omega
    subst hs_eq
    rfl
  rw [hset, ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  have hcard : S.card = ∑ s ∈ Finset.range (3 * k + 1), (s + 1) := by
    simp [S, Finset.card_sigma]
  have hmul := two_mul_sum_range_succ (3 * k)
  rw [hcard]
  omega

/-- The quadratic polynomial $\frac{9}{2} X^2 + \frac{9}{2} X + 1$ is the Ehrhart polynomial of
the $2$-dimensional reflexive mirror Fermat simplex `AlgebraicGeometry.mirrorSimplexPolytope 2`. -/
theorem isEhrhartPoly_mirrorSimplexPolytope_two :
    IsEhrhartPoly (WithLp.ofLp '' AlgebraicGeometry.mirrorSimplexPolytope 2)
      (Polynomial.C (9 / 2) * Polynomial.X ^ 2 + Polynomial.C (9 / 2) * Polynomial.X + 1) := by
  have hdim : affineDim (WithLp.ofLp '' AlgebraicGeometry.mirrorSimplexPolytope 2) = 2 :=
    affineDim_image_ofLp_of_nonempty_interior
      ⟨0, AlgebraicGeometry.zero_mem_interior_mirrorSimplexPolytope (by decide)⟩
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hdim]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))
    · exact Polynomial.natDegree_one.trans_le (by omega)
  · have hmul : 2 * ehrCount (WithLp.ofLp '' AlgebraicGeometry.mirrorSimplexPolytope 2) k =
        (3 * k + 1) * (3 * k + 2) := by
      rw [ehrCount_mirrorSimplexPolytope_two]
      have h2 := two_mul_sum_range_succ (3 * k)
      omega
    have hreal : 2 * (ehrCount (WithLp.ofLp '' AlgebraicGeometry.mirrorSimplexPolytope 2) k : ℝ) =
        (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) := by exact_mod_cast hmul
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    linarith

/-- Negative witness: the $2$-dimensional mirror Fermat simplex `mirrorSimplexPolytope 2` is
reflexive (`AlgebraicGeometry.isReflexivePolytope_mirrorSimplexPolytope`), yet is **not** a
CL-polytope because its Ehrhart polynomial $\frac{9}{2} X^2 + \frac{9}{2} X + 1$ vanishes at
$-1/3 \notin \mathrm{canonicalLine}$. -/
theorem not_isCLPolytope_mirrorSimplexPolytope_two :
    ¬ IsCLPolytope (AlgebraicGeometry.mirrorSimplexPolytope 2) := by
  intro hCL
  let p : ℝ[X] :=
    Polynomial.C (9 / 2) * Polynomial.X ^ 2 + Polynomial.C (9 / 2) * Polynomial.X + 1
  have hroot : (p.map Complex.ofRealHom).IsRoot (-1 / 3 : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Complex.ofRealHom_eq_coe]
    push_cast
    norm_num
  have hre := hCL.re_eq_neg_half_of_isEhrhartPoly isEhrhartPoly_mirrorSimplexPolytope_two hroot
  norm_num at hre

/-- Strictness witness: there exists a $2$-dimensional reflexive lattice polytope that is not a
CL-polytope. -/
theorem exists_isReflexivePolytope_not_isCLPolytope :
    ∃ P : Set (EuclideanSpace ℝ (Fin 2)),
      AlgebraicGeometry.IsReflexivePolytope P ∧ ¬ IsCLPolytope P :=
  ⟨AlgebraicGeometry.mirrorSimplexPolytope 2,
    AlgebraicGeometry.isReflexivePolytope_mirrorSimplexPolytope (by decide),
    not_isCLPolytope_mirrorSimplexPolytope_two⟩

end Witnesses

end LatticePolytope
