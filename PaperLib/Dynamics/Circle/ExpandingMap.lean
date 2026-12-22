module

public import PaperLib.Dynamics.Circle.OrderCocycle
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.Expansivity

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Expanding Circle Multiplication Maps, Arc Geometry, and Shadowing

Topological and metric geometry of circle arcs on `UnitAddCircle`, local metric scaling and sharp
ball injectivity of $E_m(z) = m \cdot z$, and general metric-space distance expansion,
Anosov--Bowen one-sided shadowing, and Baire point transitivity instantiated on `circleMulMap`.

## Main declarations
- `Dynamics.interior_circleIcc_eq_circleIoo`, `Dynamics.closure_circleIoo_eq_circleIcc`,
  `Dynamics.diam_circleIcc`: topology, interior, closure, regular closedness, and exact metric
  diameter of circle arcs.
- `Dynamics.circleMulMap`, `Dynamics.isOpenMap_circleMulMap`, `Dynamics.dist_circleMulMap_eq_iff`,
  `Dynamics.injOn_circleMulMap_ball_of_le`, `Dynamics.not_injOn_circleMulMap_ball_of_gt`,
  `Dynamics.isOpenEmbedding_domRestrict_ball_circleMulMap`: multiplication endomorphisms, openness,
  arc images, local metric scaling, torsion spacing, and sharp ball injectivity.
- `Dynamics.IsExpandingOnBalls`, `Dynamics.IsDistanceExpandingAtScale`, `Dynamics.IsPseudoOrbit`,
  `Dynamics.Shadows`, `Dynamics.HasShadowingProperty`,
  `Dynamics.IsDistanceExpandingAtScale.isPositivelyExpansiveWith`,
  `Dynamics.IsDistanceExpandingAtScale.hasShadowingProperty`,
  `Dynamics.IsTopologicallyTransitive.isPointTransitive`: metric expansion, positive expansivity,
  Anosov--Bowen shadowing, and Baire point transitivity.
- `Dynamics.isExpandingOnBalls_circleMulMap_iff`,
  `Dynamics.isDistanceExpandingAtScale_circleMulMap_iff`,
  `Dynamics.hasShadowingProperty_circleMulMap`,
  `Dynamics.exists_iterate_circleMulMap_image_eq_univ`,
  `Dynamics.isTopologicallyTransitive_circleMulMap`, `Dynamics.isPointTransitive_circleMulMap`:
  sharp expansion scales, shadowing, topological exactness, and transitivity for $E_m$ ($m \ge 2$).

## References

* Matteo Tanzi, *Mean-Field Coupled Systems and Self-Consistent Transfer Operators: A Review*,
  arXiv:2211.11245 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace UnitAddCircle
/-- Adding an integer to a real representative preserves its projection in `UnitAddCircle`. -/
theorem coe_add_int (x : ℝ) (k : ℤ) : ((x + k : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
  (coe_eq_coe_iff_exists_int_sub (x + k) x).mpr ⟨k, by ring⟩

/-- Subtracting an integer from $x \in \mathbb{R}$ preserves its projection in `UnitAddCircle`. -/
theorem coe_sub_int (x : ℝ) (k : ℤ) : ((x - k : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
  (coe_eq_coe_iff_exists_int_sub (x - k) x).mpr ⟨-k, by push_cast; ring⟩

/-- If $|x - y| \le 1 / 2$, then $d(e(x), e(y)) = |x - y|$ on `UnitAddCircle`. -/
theorem dist_coe_eq_abs_of_le_half {x y : ℝ} (hxy : |x - y| ≤ 1 / 2) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hxy)

end UnitAddCircle

namespace Dynamics
open Filter Function Set

section CircleArcTopology
/-- Every closed circle arc `circleIcc a b` is closed in `UnitAddCircle`. -/
theorem isClosed_circleIcc (a b : ℝ) : IsClosed (circleIcc a b) :=
  (isCompact_circleIcc a b).isClosed

/-- Every open circle arc `circleIoo a b` is open in `UnitAddCircle`. -/
theorem isOpen_circleIoo (a b : ℝ) : IsOpen (circleIoo a b) := by
  rw [circleIoo_def]; exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- Every open circle arc `circleIoo a b` is contained in `circleIcc a b`. -/
theorem circleIoo_subset_circleIcc (a b : ℝ) : circleIoo a b ⊆ circleIcc a b := by
  rw [circleIoo_def, circleIcc_def]; exact image_mono Ioo_subset_Icc_self

/-- Whenever $a < b$, the open circle arc `circleIoo a b` is nonempty. -/
theorem circleIoo_nonempty {a b : ℝ} (hab : a < b) : (circleIoo a b).Nonempty := by
  rw [circleIoo_def]; exact (nonempty_Ioo.mpr hab).image _

/-- Whenever $a \le b$, the closed circle arc `circleIcc a b` is nonempty. -/
theorem circleIcc_nonempty {a b : ℝ} (hab : a ≤ b) : (circleIcc a b).Nonempty := by
  rw [circleIcc_def]; exact (nonempty_Icc.mpr hab).image _

/-- If $b < a$, then `circleIcc a b` is empty. -/
@[simp] theorem circleIcc_eq_empty_of_lt {a b : ℝ} (hba : b < a) : circleIcc a b = ∅ := by
  rw [circleIcc_def, Icc_eq_empty_of_lt hba, image_empty]

/-- If $b \le a$, then `circleIoo a b` is empty. -/
@[simp] theorem circleIoo_eq_empty_of_le {a b : ℝ} (hba : b ≤ a) : circleIoo a b = ∅ := by
  rw [circleIoo_def, Ioo_eq_empty_of_le hba, image_empty]

/-- Translating both endpoints by an integer leaves `circleIcc` unchanged. -/
@[simp] theorem circleIcc_add_int (a b : ℝ) (k : ℤ) :
    circleIcc (a + k) (b + k) = circleIcc a b := by
  ext z; simp only [mem_circleIcc_iff, mem_Icc]
  exact ⟨fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x - k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_sub_int x k).trans h⟩,
    fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x + k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_add_int x k).trans h⟩⟩

/-- Translating both endpoints by an integer leaves `circleIoo` unchanged. -/
@[simp] theorem circleIoo_add_int (a b : ℝ) (k : ℤ) :
    circleIoo (a + k) (b + k) = circleIoo a b := by
  ext z; simp only [mem_circleIoo_iff, mem_Ioo]
  exact ⟨fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x - k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_sub_int x k).trans h⟩,
    fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x + k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_add_int x k).trans h⟩⟩

/-- An open arc of length $1$ on `UnitAddCircle` is the complement of its endpoint. -/
theorem circleIoo_eq_compl_singleton (a : ℝ) : circleIoo a (a + 1) = {(a : UnitAddCircle)}ᶜ := by
  ext z; simp only [mem_circleIoo_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff]
  refine ⟨fun ⟨x, ⟨hax, hxb⟩, hxz⟩ hza ↦ hax.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico
    ⟨hax.le, hxb⟩ ⟨le_rfl, by linarith⟩).mp (hxz.trans hza)), fun hz ↦ ?_⟩
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) a z : ℝ)
  have hx : x ∈ Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a z).property
  have hxz : (x : UnitAddCircle) = z := AddCircle.coe_equivIco
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hz (hxz ▸ congr_arg _ h.symm), hx.2⟩, hxz⟩

/-- Every open circle arc of length strictly greater than $1$ covers all of `UnitAddCircle`. -/
theorem circleIoo_eq_univ_of_one_lt {a b : ℝ} (hab : 1 < b - a) : circleIoo a b = Set.univ := by
  let δ : ℝ := min ((b - a - 1) / 2) (1 / 2)
  have hsub : Ico (a + δ) (a + δ + 1) ⊆ Ioo a b := fun x hx ↦ ⟨by
    linarith [hx.1, lt_min (by linarith : 0 < (b - a - 1) / 2) (by norm_num : (0 : ℝ) < 1 / 2)],
    by linarith [hx.2, min_le_left ((b - a - 1) / 2) (1 / 2)]⟩
  rw [circleIoo_def]; exact eq_univ_of_subset (image_mono hsub) (AddCircle.coe_image_Ico_eq 1 _)

/-- Whenever $b - a < 1$, the topological interior of `circleIcc a b` is `circleIoo a b`. -/
theorem interior_circleIcc_eq_circleIoo {a b : ℝ} (hab : b - a < 1) :
    interior (circleIcc a b) = circleIoo a b := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (circleIoo_subset_circleIcc a b) (isOpen_circleIoo a b))
  obtain ⟨x, hx, rfl⟩ := (mem_circleIcc_iff a b z).mp (interior_subset hz)
  have hV_open : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' interior (circleIcc a b)) :=
    isOpen_interior.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open x hz
  let δ : ℝ := min (ε / 2) ((1 - (b - a)) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by linarith)
  have hδ_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hδ_gap : b - a + δ < 1 := by linarith [min_le_right (ε / 2) ((1 - (b - a)) / 2)]
  have hax : a < x := by
    by_contra hle; have hx_eq : x = a := le_antisymm (not_lt.mp hle) hx.1
    have hy_ball : x - δ ∈ Metric.ball x ε := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    obtain ⟨w, hw, hwy⟩ := (mem_circleIcc_iff a b _).mp (interior_subset (hball hy_ball))
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub w (x - δ)).mp hwy
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hw.1] : (0 : ℝ) < (k : ℝ))
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hw.2] : (k : ℝ) < 1)
    omega
  have hxb : x < b := by
    by_contra hge; have hx_eq : x = b := le_antisymm hx.2 (not_lt.mp hge)
    have hy_ball : x + δ ∈ Metric.ball x ε := by
      rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    obtain ⟨w, hw, hwy⟩ := (mem_circleIcc_iff a b _).mp (interior_subset (hball hy_ball))
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (x + δ) w).mp hwy.symm
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hw.2] : (0 : ℝ) < (k : ℝ))
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hw.1] : (k : ℝ) < 1)
    omega
  exact (mem_circleIoo_iff a b _).mpr ⟨x, ⟨hax, hxb⟩, rfl⟩

/-- Whenever $a < b$, the topological closure of `circleIoo a b` is `circleIcc a b`. -/
theorem closure_circleIoo_eq_circleIcc {a b : ℝ} (hab : a < b) :
    closure (circleIoo a b) = circleIcc a b := by
  refine Subset.antisymm
    (closure_minimal (circleIoo_subset_circleIcc a b) (isClosed_circleIcc a b)) ?_
  rw [circleIcc_def, circleIoo_def, ← closure_Ioo hab.ne]
  exact image_closure_subset_closure_image (AddCircle.continuous_mk' 1)

/-- Every proper nonempty closed circle arc ($0 < b - a < 1$) is regular closed. -/
theorem closure_interior_circleIcc {a b : ℝ} (hab₀ : a < b) (hab₁ : b - a < 1) :
    closure (interior (circleIcc a b)) = circleIcc a b := by
  rw [interior_circleIcc_eq_circleIoo hab₁, closure_circleIoo_eq_circleIcc hab₀]

/-- Every pair of points on `UnitAddCircle` has distance at most $1 / 2$. -/
theorem dist_le_half_unitAddCircle (x y : UnitAddCircle) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]; simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x - y) one_ne_zero

/-- Every subset of `UnitAddCircle` has metric diameter at most $1 / 2$. -/
theorem diam_le_half_unitAddCircle (s : Set UnitAddCircle) : Metric.diam s ≤ 1 / 2 :=
  Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ dist_le_half_unitAddCircle x y

/-- For $a \le b$ with $b - a \le 1 / 2$, `Metric.diam (circleIcc a b) = b - a`. -/
theorem diam_circleIcc_of_le_half {a b : ℝ} (hab₀ : a ≤ b) (hab : b - a ≤ 1 / 2) :
    Metric.diam (circleIcc a b) = b - a := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hab₀) fun u hu v hv ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := (mem_circleIcc_iff a b u).mp hu
    obtain ⟨y, hy, rfl⟩ := (mem_circleIcc_iff a b v).mp hv
    refine (UnitAddCircle.dist_coe_le_abs_add_int_sub x y 0).trans ?_
    rw [Int.cast_zero, add_zero]
    exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
  · have hdist : dist (b : UnitAddCircle) (a : UnitAddCircle) = b - a := by
      rw [UnitAddCircle.dist_coe_eq_abs_of_le_half
        (by rw [abs_of_nonneg (sub_nonneg.mpr hab₀)]; exact hab),
        abs_of_nonneg (sub_nonneg.mpr hab₀)]
    exact hdist ▸ Metric.dist_le_diam_of_mem (isCompact_circleIcc a b).isBounded
      ((mem_circleIcc_iff a b _).mpr ⟨b, ⟨hab₀, le_rfl⟩, rfl⟩)
      ((mem_circleIcc_iff a b _).mpr ⟨a, ⟨le_rfl, hab₀⟩, rfl⟩)

/-- For $b - a \ge 1 / 2$, `Metric.diam (circleIcc a b) = 1 / 2`. -/
theorem diam_circleIcc_of_half_le {a b : ℝ} (hab : 1 / 2 ≤ b - a) :
    Metric.diam (circleIcc a b) = 1 / 2 := by
  refine le_antisymm (diam_le_half_unitAddCircle _) ?_
  have hdist : dist ((a + 1 / 2 : ℝ) : UnitAddCircle) (a : UnitAddCircle) = 1 / 2 := by
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]; norm_num
  exact hdist ▸ Metric.dist_le_diam_of_mem (isCompact_circleIcc a b).isBounded
    ((mem_circleIcc_iff a b _).mpr ⟨a + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩)
    ((mem_circleIcc_iff a b _).mpr ⟨a, ⟨le_rfl, by linarith⟩, rfl⟩)

/-- Exact diameter: for $a \le b$, $\mathrm{diam}([a, b]_{\mathbb{S}}) = \min(b - a, 1/2)$. -/
theorem diam_circleIcc {a b : ℝ} (hab : a ≤ b) :
    Metric.diam (circleIcc a b) = min (b - a) (1 / 2) := by
  rcases le_total (b - a) (1 / 2) with hle | hge
  · rw [diam_circleIcc_of_le_half hab hle, min_eq_left hle]
  · rw [diam_circleIcc_of_half_le hge, min_eq_right hge]

/-- The metric diameter of `UnitAddCircle` equals $1 / 2$. -/
@[simp] theorem diam_univ_unitAddCircle : Metric.diam (Set.univ : Set UnitAddCircle) = 1 / 2 :=
  circleIcc_eq_univ_of_one_le (a := 0) (b := 1) (by norm_num) ▸
    diam_circleIcc_of_half_le (by norm_num)

end CircleArcTopology

section CircleMulMapProperties
private lemma isOpenEmbedding_domRestrict_of_injOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (hopen : IsOpenMap f) {U : Set X}
    (hU : IsOpen U) (hinj : InjOn f U) : Topology.IsOpenEmbedding (U.domRestrict f) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.comp continuous_subtypeVal) (Set.injOn_iff_injective.mp hinj)
    (hopen.comp hU.isOpenEmbedding_subtypeVal.isOpenMap)

/-- The multiplication-by-$m$ endomorphism $E_m : \mathbb{S} \to \mathbb{S}$, $z \mapsto m \cdot z$,
on `UnitAddCircle` for $m \in \mathbb{N}$. -/
def circleMulMap (m : ℕ) (z : UnitAddCircle) : UnitAddCircle := m • z

/-- Definitional unfolding of `circleMulMap m` as scalar multiplication $z \mapsto m \cdot z$. -/
lemma circleMulMap_def (m : ℕ) : circleMulMap m = fun z : UnitAddCircle ↦ m • z := rfl

/-- Pointwise evaluation of `circleMulMap m` at $z \in \mathbb{S}$. -/
@[simp, grind =] lemma circleMulMap_apply (m : ℕ) (z : UnitAddCircle) :
    circleMulMap m z = m • z := rfl

/-- The degree-$0$ multiplication map `circleMulMap 0` is identically zero. -/
lemma circleMulMap_zero_left (z : UnitAddCircle) : circleMulMap 0 z = 0 := zero_nsmul z

/-- The degree-$1$ multiplication map `circleMulMap 1` is the identity on `UnitAddCircle`. -/
lemma circleMulMap_one_left (z : UnitAddCircle) : circleMulMap 1 z = z := one_nsmul z

/-- For every $m \in \mathbb{N}$, `circleMulMap m` fixes $0$. -/
theorem circleMulMap_zero (m : ℕ) : circleMulMap m 0 = 0 := smul_zero m

/-- For every $m \in \mathbb{N}$, `circleMulMap m` is additive on `UnitAddCircle`. -/
lemma circleMulMap_add (m : ℕ) (x y : UnitAddCircle) :
    circleMulMap m (x + y) = circleMulMap m x + circleMulMap m y := smul_add m x y

/-- For every $m \in \mathbb{N}$, `circleMulMap m` preserves subtraction. -/
theorem circleMulMap_sub (m : ℕ) (x y : UnitAddCircle) :
    circleMulMap m (x - y) = circleMulMap m x - circleMulMap m y := smul_sub m x y

/-- For every $m \in \mathbb{N}$, `circleMulMap m` commutes with negation. -/
theorem circleMulMap_neg (m : ℕ) (x : UnitAddCircle) :
    circleMulMap m (-x) = -circleMulMap m x := smul_neg m x

/-- On real representatives, `circleMulMap m` acts as $e(x) \mapsto e(m x)$. -/
theorem circleMulMap_coe (m : ℕ) (x : ℝ) :
    circleMulMap m (x : UnitAddCircle) = (((m : ℝ) * x) : UnitAddCircle) := by
  rw [circleMulMap_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- Composition of `circleMulMap m` and `circleMulMap k` is `circleMulMap (m * k)`. -/
@[simp, grind =] theorem circleMulMap_comp (m k : ℕ) :
    circleMulMap m ∘ circleMulMap k = circleMulMap (m * k) :=
  funext fun z ↦ by simp [mul_smul]

/-- The $n$-th iterate of `circleMulMap m` is `circleMulMap (m ^ n)`. -/
@[simp, grind =] theorem circleMulMap_iterate (m n : ℕ) :
    (circleMulMap m)^[n] = circleMulMap (m ^ n) := by
  induction n with
  | zero => ext z; simp
  | succ n ih => rw [Function.iterate_succ', ih, circleMulMap_comp, pow_succ']

/-- In fundamental-domain coordinates on $[0, 1)$, `circleMulMap m` acts as $x \mapsto \{m x\}$. -/
theorem equivIco_circleMulMap_coe (m : ℕ) (x : ℝ) :
    (AddCircle.equivIco (1 : ℝ) 0 (circleMulMap m (x : UnitAddCircle)) : ℝ) =
      Int.fract ((m : ℝ) * x) := by
  rw [circleMulMap_coe]; simpa using AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) ((m : ℝ) * x)

/-- For every $m \in \mathbb{N}$, `circleMulMap m` is continuous. -/
@[continuity, fun_prop] theorem continuous_circleMulMap (m : ℕ) : Continuous (circleMulMap m) :=
  continuous_const_smul m

/-- For every $m \ge 1$, `circleMulMap m` is surjective on `UnitAddCircle`. -/
theorem surjective_circleMulMap {m : ℕ} (hm : 1 ≤ m) : Surjective (circleMulMap m) := fun z ↦ by
  induction z using QuotientAddGroup.induction_on with | H x =>
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨((x / (m : ℝ)) : UnitAddCircle), by rw [circleMulMap_coe, mul_div_cancel₀ _ hm0]⟩

/-- The degenerate map `circleMulMap 0` is not surjective on `UnitAddCircle`. -/
theorem not_surjective_circleMulMap_zero : ¬ Surjective (circleMulMap 0) := fun hsurj ↦ by
  obtain ⟨z, hz⟩ := hsurj ((1 / 2 : ℝ) : UnitAddCircle); rw [circleMulMap_zero_left] at hz
  have hhalf : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (1 : ℝ)
  linarith [congr_arg norm hz, norm_zero (E := UnitAddCircle)]

/-- For every $m \ge 1$, `circleMulMap m` is an open map on `UnitAddCircle`. -/
theorem isOpenMap_circleMulMap {m : ℕ} (hm : 1 ≤ m) : IsOpenMap (circleMulMap m) := fun U hU ↦ by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have himg : circleMulMap m '' U = ((↑) : ℝ → UnitAddCircle) ''
      ((fun x : ℝ ↦ (m : ℝ) * x) '' (((↑) : ℝ → UnitAddCircle) ⁻¹' U)) := by
    ext y; simp only [mem_image, mem_preimage]
    refine ⟨fun ⟨z, hzU, hzy⟩ ↦ ?_, fun ⟨_, ⟨x, hxU, rfl⟩, hy⟩ ↦
      ⟨x, hxU, (circleMulMap_coe m x).trans hy⟩⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨(m : ℝ) * x, ⟨x, hzU, rfl⟩, (circleMulMap_coe m x).symm.trans hzy⟩
  exact himg ▸ QuotientAddGroup.isOpenMap_coe _
    ((Homeomorph.mulLeft₀ (m : ℝ) hm0).isOpenMap _ (hU.preimage (AddCircle.continuous_mk' 1)))

/-- The degenerate map `circleMulMap 0` is not an open map on `UnitAddCircle`. -/
theorem not_isOpenMap_circleMulMap_zero : ¬ IsOpenMap (circleMulMap 0) := by
  intro hopen
  have h0_open : IsOpen ({(0 : UnitAddCircle)} : Set UnitAddCircle) :=
    (show circleMulMap 0 '' Set.univ = {(0 : UnitAddCircle)} by ext z; simp [eq_comm]) ▸
      hopen Set.univ isOpen_univ
  have hpre : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' {(0 : UnitAddCircle)}) :=
    h0_open.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 (by simp)
  let x : ℝ := min (ε / 2) (1 / 2)
  have hx_pos : 0 < x := lt_min (half_pos hε) (by norm_num)
  have hx_lt1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hx0 : (x : UnitAddCircle) = 0 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))
  exact hx_pos.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hx_pos.le, hx_lt1⟩).mp hx0)

/-- For $m \ge 1$, `circleMulMap m` maps `circleIcc a b` onto `circleIcc (m * a) (m * b)`. -/
theorem image_circleMulMap_circleIcc {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    circleMulMap m '' circleIcc a b = circleIcc ((m : ℝ) * a) ((m : ℝ) * b) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  ext z; simp only [mem_image, mem_circleIcc_iff, mem_Icc]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, ⟨hax, hxb⟩, rfl⟩, rfl⟩
    exact ⟨(m : ℝ) * x, ⟨mul_le_mul_of_nonneg_left hax hm_pos.le,
      mul_le_mul_of_nonneg_left hxb hm_pos.le⟩, (circleMulMap_coe m x).symm⟩
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    exact ⟨((y / (m : ℝ)) : UnitAddCircle),
      ⟨y / (m : ℝ), ⟨(le_div_iff₀' hm_pos).mpr hay, (div_le_iff₀' hm_pos).mpr hyb⟩, rfl⟩,
      by rw [circleMulMap_coe, mul_div_cancel₀ _ hm_pos.ne']⟩

/-- For $m \ge 1$, `circleMulMap m` maps `circleIoo a b` onto `circleIoo (m * a) (m * b)`. -/
theorem image_circleMulMap_circleIoo {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    circleMulMap m '' circleIoo a b = circleIoo ((m : ℝ) * a) ((m : ℝ) * b) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  ext z; simp only [mem_image, mem_circleIoo_iff, mem_Ioo]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, ⟨hax, hxb⟩, rfl⟩, rfl⟩
    exact ⟨(m : ℝ) * x, ⟨mul_lt_mul_of_pos_left hax hm_pos,
      mul_lt_mul_of_pos_left hxb hm_pos⟩, (circleMulMap_coe m x).symm⟩
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    exact ⟨((y / (m : ℝ)) : UnitAddCircle),
      ⟨y / (m : ℝ), ⟨(lt_div_iff₀' hm_pos).mpr hay, (div_lt_iff₀' hm_pos).mpr hyb⟩, rfl⟩,
      by rw [circleMulMap_coe, mul_div_cancel₀ _ hm_pos.ne']⟩

/-- Norm bound for `circleMulMap m`: $\|E_m(z)\| \le m \|z\|$ for all $z \in \mathbb{S}$. -/
lemma norm_circleMulMap_le (m : ℕ) (z : UnitAddCircle) : ‖circleMulMap m z‖ ≤ (m : ℝ) * ‖z‖ :=
  norm_nsmul_le

/-- Global Lipschitz bound for `circleMulMap m`: $d(E_m(x), E_m(y)) \le m \, d(x, y)$. -/
theorem dist_circleMulMap_le (m : ℕ) (x y : UnitAddCircle) :
    dist (circleMulMap m x) (circleMulMap m y) ≤ (m : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← circleMulMap_sub]; exact norm_circleMulMap_le m (x - y)

/-- For every $m \in \mathbb{N}$, `circleMulMap m` is $m$-Lipschitz. -/
theorem lipschitzWith_circleMulMap (m : ℕ) : LipschitzWith m (circleMulMap m) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_circleMulMap_le m x y

/-- Exact norm-scaling characterization: $\|E_m(z)\| = m \|z\|$ iff $m \|z\| \le 1 / 2$. -/
theorem norm_circleMulMap_eq_iff (m : ℕ) (z : UnitAddCircle) :
    ‖circleMulMap m z‖ = (m : ℝ) * ‖z‖ ↔ (m : ℝ) * ‖z‖ ≤ 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · rw [← h]; simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := circleMulMap m z) one_ne_zero
  · induction z using QuotientAddGroup.induction_on with | H r =>
    let u : ℝ := r - (round r : ℝ)
    have habs : |(m : ℝ) * u| = (m : ℝ) * ‖(r : UnitAddCircle)‖ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), UnitAddCircle.norm_eq]
    rw [show circleMulMap m (r : UnitAddCircle) = (((m : ℝ) * u) : UnitAddCircle) by
      rw [← UnitAddCircle.coe_sub_int r (round r), circleMulMap_coe]]
    exact ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by simpa [habs] using hle)).trans habs

/-- Exact local metric scaling: $d(E_m(x), E_m(y)) = m \, d(x, y)$ iff $m \, d(x, y) \le 1 / 2$. -/
theorem dist_circleMulMap_eq_iff (m : ℕ) (x y : UnitAddCircle) :
    dist (circleMulMap m x) (circleMulMap m y) = (m : ℝ) * dist x y ↔
      (m : ℝ) * dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← circleMulMap_sub]; exact norm_circleMulMap_eq_iff m (x - y)

/-- For $m \ge 1$ and $d(x, y) \le 1 / (2 m)$, $d(E_m(x), E_m(y)) = m \, d(x, y)$. -/
theorem dist_circleMulMap_eq_of_le {m : ℕ} (hm : 1 ≤ m) {x y : UnitAddCircle}
    (hxy : dist x y ≤ 1 / (2 * (m : ℝ))) :
    dist (circleMulMap m x) (circleMulMap m y) = (m : ℝ) * dist x y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine (dist_circleMulMap_eq_iff m x y).mpr ?_
  calc (m : ℝ) * dist x y ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hxy hm_pos.le
    _ = 1 / 2 := by field_simp

/-- For $m \ge 1$ and $d(x, y) < 1 / (2 m)$, $d(E_m(x), E_m(y)) = m \, d(x, y)$. -/
theorem dist_circleMulMap_eq_of_lt {m : ℕ} (hm : 1 ≤ m) {x y : UnitAddCircle}
    (hxy : dist x y < 1 / (2 * (m : ℝ))) :
    dist (circleMulMap m x) (circleMulMap m y) = (m : ℝ) * dist x y :=
  dist_circleMulMap_eq_of_le hm hxy.le

/-- For $m \ge 1$ and $1 / (2 m) < d(x, y)$, one has $d(E_m(x), E_m(y)) < m \, d(x, y)$. -/
theorem dist_circleMulMap_lt_of_gt {m : ℕ} (hm : 1 ≤ m) {x y : UnitAddCircle}
    (hxy : 1 / (2 * (m : ℝ)) < dist x y) :
    dist (circleMulMap m x) (circleMulMap m y) < (m : ℝ) * dist x y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcancel : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
  exact (dist_le_half_unitAddCircle _ _).trans_lt
    (by linarith [mul_lt_mul_of_pos_left hxy hm_pos])

/-- Nonzero $m$-torsion points $z \ne 0$ of `circleMulMap m` ($m \ge 1$) satisfy $1 \le m \|z\|$. -/
theorem one_le_mul_norm_of_circleMulMap_eq_zero {m : ℕ} (hm : 1 ≤ m) {z : UnitAddCircle}
    (hz : z ≠ 0) (hmz : circleMulMap m z = 0) : 1 ≤ (m : ℝ) * ‖z‖ := by
  induction z using QuotientAddGroup.induction_on with | H r =>
  let u : ℝ := r - (round r : ℝ)
  have hu_coe : (u : UnitAddCircle) = (r : UnitAddCircle) := UnitAddCircle.coe_sub_int r (round r)
  have hu_ne : u ≠ 0 := fun h0 ↦ hz (by rw [← hu_coe, h0, AddCircle.coe_zero])
  have hmu_zero : (((m : ℝ) * u) : UnitAddCircle) = 0 := by
    rw [← circleMulMap_coe, hu_coe, hmz]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hmu_zero
  rw [zsmul_eq_mul, mul_one] at hk
  have hk_ne : k ≠ 0 := fun hk0 ↦ hu_ne ((mul_eq_zero.mp
    (by rw [hk0, Int.cast_zero] at hk; exact hk.symm)).resolve_left
      (Nat.cast_ne_zero.mpr (by omega)))
  calc (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk_ne
    _ = (m : ℝ) * ‖(r : UnitAddCircle)‖ := by
        rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), UnitAddCircle.norm_eq]

/-- If $m \ge 1$, $d(x, y) < 1 / m$, and $E_m(x) = E_m(y)$, then $x = y$. -/
theorem eq_of_circleMulMap_eq_of_dist_lt {m : ℕ} (hm : 1 ≤ m) {x y : UnitAddCircle}
    (hdist : dist x y < 1 / (m : ℝ)) (heq : circleMulMap m x = circleMulMap m y) : x = y := by
  by_contra hne
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hge : 1 ≤ (m : ℝ) * dist x y := by
    simpa [dist_eq_norm] using one_le_mul_norm_of_circleMulMap_eq_zero hm (sub_ne_zero.mpr hne)
      (by rw [circleMulMap_sub, heq, sub_self])
  linarith [(mul_lt_mul_of_pos_left hdist hm_pos).trans_eq (mul_one_div_cancel hm_pos.ne')]

/-- For $m \ge 1$ and $r \le 1 / (2 m)$, `circleMulMap m` is injective on $B(x, r)$. -/
theorem injOn_circleMulMap_ball_of_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : r ≤ 1 / (2 * (m : ℝ))) (x : UnitAddCircle) :
    InjOn (circleMulMap m) (Metric.ball x r) := by
  intro y hy z hz hfyz
  have h2r : 2 * r ≤ 1 / (m : ℝ) := by linarith [show 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) by ring]
  exact eq_of_circleMulMap_eq_of_dist_lt hm
    ((by linarith [dist_triangle_right y z x, Metric.mem_ball.mp hy, Metric.mem_ball.mp hz] :
      dist y z < 2 * r).trans_le h2r) hfyz

/-- For $m \ge 1$, `circleMulMap m` is injective on every open ball of radius $1 / (2 m)$. -/
theorem injOn_circleMulMap_ball {m : ℕ} (hm : 1 ≤ m) (x : UnitAddCircle) :
    InjOn (circleMulMap m) (Metric.ball x (1 / (2 * (m : ℝ)))) :=
  injOn_circleMulMap_ball_of_le hm le_rfl x

/-- For $m \ge 2$ and $r > 1 / (2 m)$, `circleMulMap m` is not injective on $B(x, r)$. -/
theorem not_injOn_circleMulMap_ball_of_gt {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : 1 / (2 * (m : ℝ)) < r) (x : UnitAddCircle) :
    ¬ InjOn (circleMulMap m) (Metric.ball x r) := by
  intro hinj
  let δ : ℝ := 1 / (2 * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  let y : UnitAddCircle := x + (δ : UnitAddCircle); let z : UnitAddCircle := x - (δ : UnitAddCircle)
  have hnorm_δ : ‖(δ : UnitAddCircle)‖ = δ := by
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_of_pos hδ_pos]; linarith), abs_of_pos hδ_pos]
  have hy_ball : y ∈ Metric.ball x r := by
    rwa [Metric.mem_ball, dist_eq_norm, show y - x = (δ : UnitAddCircle) by dsimp [y]; abel,
      hnorm_δ]
  have hz_ball : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - x = -(δ : UnitAddCircle) by dsimp [z]; abel,
      norm_neg, hnorm_δ]; exact hr
  have hfyz : circleMulMap m y = circleMulMap m z := by
    rw [circleMulMap_add, circleMulMap_sub, eq_sub_iff_add_eq, add_assoc, ← circleMulMap_add,
      ← AddCircle.coe_add, circleMulMap_coe,
      show (m : ℝ) * (δ + δ) = 1 by dsimp [δ]; field_simp; norm_num,
      AddCircle.coe_period, add_zero]
  have hyz_eq : y = z := hinj hy_ball hz_ball hfyz
  have h2δ_zero : ((δ + δ : ℝ) : UnitAddCircle) = 0 :=
    (show y - z = ((δ + δ : ℝ) : UnitAddCircle) by rw [AddCircle.coe_add]; dsimp [y, z]; abel) ▸
      sub_eq_zero.mpr hyz_eq
  have h2δ_eq : δ + δ = 0 :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by linarith, by linarith⟩).mp h2δ_zero
  linarith

/-- For $m \ge 1$ and $r \le 1 / (2 m)$, the restriction of `circleMulMap m` to $B(x, r)$ is an
open topological embedding. -/
theorem isOpenEmbedding_domRestrict_ball_circleMulMap {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : r ≤ 1 / (2 * (m : ℝ))) (x : UnitAddCircle) :
    Topology.IsOpenEmbedding ((Metric.ball x r).domRestrict (circleMulMap m)) :=
  isOpenEmbedding_domRestrict_of_injOn (continuous_circleMulMap m)
    (isOpenMap_circleMulMap hm) Metric.isOpen_ball (injOn_circleMulMap_ball_of_le hm hr x)

end CircleMulMapProperties

/-! ### Distance expansion, Anosov--Bowen shadowing, and Baire point transitivity -/

section ExpandingAndShadowing

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]
/-- Expansion on balls at scale $\xi > 0$ with rate $\lambda > 1$: local $\lambda$-expansion up to
$\xi$ and topological embedding of $f|_{B(x, \xi)}$ for all $x$. -/
def IsExpandingOnBalls (f : X → X) (ξ lam : ℝ) : Prop :=
  0 < ξ ∧ 1 < lam ∧ (∀ x y : X, dist x y ≤ ξ → lam * dist x y ≤ dist (f x) (f y)) ∧
    ∀ x : X, Topology.IsEmbedding ((Metric.ball x ξ).domRestrict f)

/-- Definitional equality for `IsExpandingOnBalls`. -/
lemma isExpandingOnBalls_def (f : X → X) (ξ lam : ℝ) :
    IsExpandingOnBalls f ξ lam =
      (0 < ξ ∧ 1 < lam ∧ (∀ x y : X, dist x y ≤ ξ → lam * dist x y ≤ dist (f x) (f y)) ∧
        ∀ x : X, Topology.IsEmbedding ((Metric.ball x ξ).domRestrict f)) := rfl

/-- Characterization of `IsExpandingOnBalls` by scale, expansion factor, and ball embeddings. -/
@[simp, grind =] lemma isExpandingOnBalls_iff {f : X → X} {ξ lam : ℝ} :
    IsExpandingOnBalls f ξ lam ↔
      0 < ξ ∧ 1 < lam ∧ (∀ x y : X, dist x y ≤ ξ → lam * dist x y ≤ dist (f x) (f y)) ∧
        ∀ x : X, Topology.IsEmbedding ((Metric.ball x ξ).domRestrict f) := Iff.rfl

/-- A self-map $f : X \to X$ is distance-expanding at scale $\xi > 0$ with factor $\lambda > 1$ if
$d(f(x), f(y)) \ge \lambda \, d(x, y)$ whenever $d(x, y) < 2 \xi$. -/
def IsDistanceExpandingAtScale (f : X → X) (ξ lam : ℝ) : Prop :=
  0 < ξ ∧ 1 < lam ∧ ∀ x y : X, dist x y < 2 * ξ → lam * dist x y ≤ dist (f x) (f y)

/-- Definitional equality for `IsDistanceExpandingAtScale`. -/
lemma isDistanceExpandingAtScale_def (f : X → X) (ξ lam : ℝ) :
    IsDistanceExpandingAtScale f ξ lam =
      (0 < ξ ∧ 1 < lam ∧ ∀ x y : X, dist x y < 2 * ξ → lam * dist x y ≤ dist (f x) (f y)) := rfl

/-- Characterization of `IsDistanceExpandingAtScale` by scale, factor, and local expansion. -/
@[simp, grind =] lemma isDistanceExpandingAtScale_iff {f : X → X} {ξ lam : ℝ} :
    IsDistanceExpandingAtScale f ξ lam ↔
      0 < ξ ∧ 1 < lam ∧ ∀ x y : X, dist x y < 2 * ξ → lam * dist x y ≤ dist (f x) (f y) :=
  Iff.rfl

/-- Ball expansion at scale $\xi$ implies distance expansion at scale $\xi / 2$. -/
theorem IsExpandingOnBalls.isDistanceExpandingAtScale_half {f : X → X} {ξ lam : ℝ}
    (h : IsExpandingOnBalls f ξ lam) : IsDistanceExpandingAtScale f (ξ / 2) lam :=
  ⟨half_pos h.1, h.2.1, fun x y hxy ↦ h.2.2.1 x y (by linarith)⟩

/-- A sequence $x : \mathbb{N} \to X$ is a one-sided $\delta$-pseudo-orbit of $f : X \to X$ if
$d(f(x_n), x_{n+1}) < \delta$ for all $n \in \mathbb{N}$. -/
def IsPseudoOrbit (f : X → X) (δ : ℝ) (x : ℕ → X) : Prop := ∀ n : ℕ, dist (f (x n)) (x (n + 1)) < δ

/-- Definitional equality for `IsPseudoOrbit`. -/
lemma isPseudoOrbit_def (f : X → X) (δ : ℝ) (x : ℕ → X) :
    IsPseudoOrbit f δ x = ∀ n : ℕ, dist (f (x n)) (x (n + 1)) < δ := rfl

/-- Characterization of `IsPseudoOrbit` via stepwise distance bounds. -/
@[simp, grind =] lemma isPseudoOrbit_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsPseudoOrbit f δ x ↔ ∀ n : ℕ, dist (f (x n)) (x (n + 1)) < δ := Iff.rfl

/-- Every forward orbit $n \mapsto f^n(x)$ is a $\delta$-pseudo-orbit for every $\delta > 0$. -/
theorem isPseudoOrbit_iterate {f : X → X} {δ : ℝ} (hδ : 0 < δ) (x : X) :
    IsPseudoOrbit f δ (fun n ↦ f^[n] x) := fun n ↦ by
  dsimp only; rw [Function.iterate_succ_apply', dist_self]; exact hδ

/-- A point $y \in X$ $\varepsilon$-shadows $x : \mathbb{N} \to X$ under $f : X \to X$ if
$d(f^n(y), x_n) < \varepsilon$ for all $n \in \mathbb{N}$. -/
def Shadows (f : X → X) (ε : ℝ) (x : ℕ → X) (y : X) : Prop := ∀ n : ℕ, dist (f^[n] y) (x n) < ε

/-- Definitional equality for `Shadows`. -/
lemma shadows_def (f : X → X) (ε : ℝ) (x : ℕ → X) (y : X) :
    Shadows f ε x y = ∀ n : ℕ, dist (f^[n] y) (x n) < ε := rfl

/-- Characterization of `Shadows` via uniform orbit-distance bounds. -/
@[simp, grind =] lemma shadows_iff {f : X → X} {ε : ℝ} {x : ℕ → X} {y : X} :
    Shadows f ε x y ↔ ∀ n : ℕ, dist (f^[n] y) (x n) < ε := Iff.rfl

/-- Every true forward orbit $n \mapsto f^n(y)$ is $\varepsilon$-shadowed by $y$ for every
$\varepsilon > 0$. -/
theorem shadows_iterate {f : X → X} {ε : ℝ} (hε : 0 < ε) (y : X) :
    Shadows f ε (fun n ↦ f^[n] y) y := fun n ↦ by
  dsimp only; rw [dist_self]; exact hε

/-- One-sided shadowing property: for every $\varepsilon > 0$ there exists $\delta > 0$ such that
every $\delta$-pseudo-orbit is $\varepsilon$-shadowed by some point of $X$. -/
def HasShadowingProperty (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsPseudoOrbit f δ x → ∃ y : X, Shadows f ε x y

/-- Definitional equality for `HasShadowingProperty`. -/
lemma hasShadowingProperty_def (f : X → X) :
    HasShadowingProperty f =
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsPseudoOrbit f δ x → ∃ y : X, Shadows f ε x y) := rfl

/-- Characterization of `HasShadowingProperty` via $\varepsilon$-shadowing of pseudo-orbits. -/
@[simp, grind =] lemma hasShadowingProperty_iff {f : X → X} :
    HasShadowingProperty f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsPseudoOrbit f δ x → ∃ y : X, Shadows f ε x y := Iff.rfl

end PseudoMetric

section Metric
variable {X : Type*} [MetricSpace X]
/-- Every map distance-expanding at scale $\xi$ is positively expansive with constant $\xi$. -/
theorem IsDistanceExpandingAtScale.isPositivelyExpansiveWith {f : X → X} {ξ lam : ℝ}
    (h : IsDistanceExpandingAtScale f ξ lam) : IsPositivelyExpansiveWith ξ f := by
  rcases h with ⟨hξ, hlam, hexp⟩; refine isPositivelyExpansiveWith_iff.mpr ⟨hξ, fun x y hxy ↦ ?_⟩
  have hpow : ∀ n : ℕ, lam ^ n * dist x y ≤ dist (f^[n] x) (f^[n] y) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hlam.le)).trans
        (hexp _ _ ((hxy n).trans_lt (by linarith)))
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (dist_pos.mpr hne) hξ)
    (inv_lt_one_of_one_lt₀ hlam)
  have hlam_pos : 0 < lam ^ n := pow_pos (zero_lt_one.trans hlam) n; rw [inv_pow] at hn
  have hmul := mul_lt_mul_of_pos_left hn (mul_pos hlam_pos hξ)
  have hsimp1 : lam ^ n * ξ * (lam ^ n)⁻¹ = ξ := by field_simp
  have hsimp2 : lam ^ n * ξ * (dist x y / ξ) = lam ^ n * dist x y := by field_simp
  linarith [hpow n, hxy n]

end Metric

section CompactShadowing
variable {X : Type*} [MetricSpace X] [CompactSpace X]
private lemma exists_uniform_ball_subset_image_ball {f : X → X} (hf : Continuous f)
    (hopen : IsOpenMap f) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ₀ > 0, ∀ x : X, Metric.ball (f x) δ₀ ⊆ f '' Metric.ball x ξ := by
  by_contra! hnot
  have hseq : ∀ k : ℕ, ∃ p q : X,
      dist (f p) q < 1 / ((k : ℝ) + 1) ∧ q ∉ f '' Metric.ball p ξ := fun k ↦ by
    obtain ⟨x, hx⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨q, hq_ball, hq_not⟩ := Set.not_subset.mp hx
    rw [Metric.mem_ball, dist_comm] at hq_ball
    exact ⟨x, q, hq_ball, hq_not⟩
  choose p q hpq using hseq
  obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (p k))
  have hf_lim : Tendsto (fun k ↦ f (p (φ k))) atTop (nhds (f z)) := (hf.tendsto z).comp hφ_lim
  have hdist_zero : Tendsto (fun k ↦ dist (f (p (φ k))) (q (φ k))) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hpq (φ k)).1.le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hq_lim : Tendsto (fun k ↦ q (φ k)) atTop (nhds (f z)) := by
    rw [Metric.tendsto_nhds] at hf_lim ⊢; intro ε hε
    filter_upwards [hf_lim (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp hdist_zero) (ε / 2) (half_pos hε)] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk2
    linarith [dist_triangle (q (φ k)) (f (p (φ k))) (f z), dist_comm (q (φ k)) (f (p (φ k)))]
  have hev1 : ∀ᶠ k in atTop, q (φ k) ∈ f '' Metric.ball z (ξ / 2) :=
    hq_lim.eventually ((hopen _ Metric.isOpen_ball).mem_nhds
      ⟨z, Metric.mem_ball_self (half_pos hξ), rfl⟩)
  obtain ⟨k, hqk, hpk⟩ := (hev1.and ((Metric.tendsto_nhds.mp hφ_lim) (ξ / 2) (half_pos hξ))).exists
  refine (hpq (φ k)).2 (Set.image_mono (fun w hw ↦ ?_) hqk)
  rw [Metric.mem_ball] at hw ⊢; change dist (p (φ k)) z < ξ / 2 at hpk
  linarith [dist_triangle w z (p (φ k)), dist_comm (p (φ k)) z]

/-- **Anosov--Bowen Shadowing Theorem** for expanding endomorphisms: every continuous open
distance-expanding self-map on a compact metric space has the one-sided shadowing property. -/
theorem IsDistanceExpandingAtScale.hasShadowingProperty {f : X → X} {ξ lam : ℝ}
    (h : IsDistanceExpandingAtScale f ξ lam) (hf : Continuous f) (hopen : IsOpenMap f) :
    HasShadowingProperty f := by
  rcases h with ⟨hξ, hlam, hexp⟩
  obtain ⟨δ₀, hδ₀, hball⟩ := exists_uniform_ball_subset_image_ball hf hopen hξ; intro ε hε
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  let r : ℝ := min (min (ε / 2) (ξ / 2)) (δ₀ / (2 * lam))
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hε) (half_pos hξ)) (by positivity)
  have hr_ε : r < ε := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hr_δ₀ : lam * r < δ₀ := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right _ _ : r ≤ δ₀ / (2 * lam)) hlam_pos.le
    linarith [show lam * (δ₀ / (2 * lam)) = δ₀ / 2 by field_simp]
  let δ : ℝ := (lam - 1) * r
  refine ⟨δ, mul_pos (sub_pos.mpr hlam) hr_pos, fun x hx ↦ ?_⟩
  have hstep : ∀ n : ℕ, Metric.closedBall (x (n + 1)) r ⊆ f '' Metric.closedBall (x n) r := by
    intro n w hw
    have hw_le : dist (x (n + 1)) w ≤ r := by simpa only [Metric.mem_closedBall, dist_comm] using hw
    have hw_dist : dist (f (x n)) w < δ₀ := calc
      dist (f (x n)) w ≤ dist (f (x n)) (x (n + 1)) + dist (x (n + 1)) w := dist_triangle _ _ _
      _ < δ + r := add_lt_add_of_lt_of_le (hx n) hw_le
      _ = lam * r := by dsimp only [δ]; ring
      _ < δ₀ := hr_δ₀
    obtain ⟨z, hz_ball, rfl⟩ :=
      hball (x n) (by simpa only [Metric.mem_ball, dist_comm] using hw_dist)
    refine ⟨z, ?_, rfl⟩
    have hexp_z := hexp z (x n) ((Metric.mem_ball.mp hz_ball).trans (by linarith))
    have hfw : dist (f z) (f (x n)) ≤ lam * r := calc
      dist (f z) (f (x n)) = dist (f (x n)) (f z) := dist_comm _ _
      _ ≤ dist (f (x n)) (x (n + 1)) + dist (x (n + 1)) (f z) := dist_triangle _ _ _
      _ ≤ δ + r := add_le_add (hx n).le hw_le
      _ = lam * r := by dsimp only [δ]; ring
    exact Metric.mem_closedBall.mpr (le_of_mul_le_mul_left (hexp_z.trans hfw) hlam_pos)
  let K : ℕ → Set X := fun N ↦ ⋂ k ∈ Finset.range (N + 1), (f^[k]) ⁻¹' Metric.closedBall (x k) r
  have hex_fin : ∀ N : ℕ, (K N).Nonempty := by
    intro N
    suffices hN : ∀ m : ℕ, ∃ z ∈ Metric.closedBall (x m) r,
        ∀ j ≤ N, m ≤ j → f^[j - m] z ∈ Metric.closedBall (x j) r by
      obtain ⟨y, _, hy⟩ := hN 0
      refine ⟨y, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
      simpa using hy k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.zero_le k)
    intro m
    by_cases hmN : N < m
    · exact ⟨x m, Metric.mem_closedBall_self hr_pos.le,
        fun j hj hmj ↦ absurd (hj.trans_lt hmN) (not_lt.mpr hmj)⟩
    · push Not at hmN
      obtain ⟨d, rfl⟩ : ∃ d, N = m + d := Nat.exists_eq_add_of_le hmN; clear hmN
      induction d generalizing m with
      | zero =>
        refine ⟨x m, Metric.mem_closedBall_self hr_pos.le, fun j hj hmj ↦ ?_⟩
        obtain rfl : j = m := by omega
        simpa only [Nat.sub_self, Function.iterate_zero_apply] using
          Metric.mem_closedBall_self hr_pos.le
      | succ d ih =>
        obtain ⟨w, hw_mem, hw_tail⟩ := ih (m + 1)
        obtain ⟨z, hz_mem, hfz⟩ := hstep m hw_mem
        refine ⟨z, hz_mem, fun j hj hmj ↦ ?_⟩
        rcases eq_or_lt_of_le hmj with rfl | hlt
        · rw [Nat.sub_self, Function.iterate_zero_apply]; exact hz_mem
        · rw [show j - m = (j - (m + 1)) + 1 by omega, Function.iterate_succ_apply, hfz]
          exact hw_tail j (by omega) (by omega)
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦
    isClosed_biInter fun k _ ↦ Metric.isClosed_closedBall.preimage (hf.iterate k)
  have hK_step : ∀ N, K (N + 1) ⊆ K N := fun N z hz ↦
    Set.mem_iInter₂.mpr fun k hk ↦
      Set.mem_iInter₂.mp hz k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hK_step hex_fin (hK_closed 0).isCompact hK_closed
  exact ⟨y, fun n ↦ (Metric.mem_closedBall.mp (Set.mem_iInter₂.mp (Set.mem_iInter.mp hy n) n
    (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans_lt hr_ε⟩

end CompactShadowing

section Transitivity
variable {X : Type*} [TopologicalSpace X]
/-- **Birkhoff Transitivity Theorem**: on a nonempty second-countable Baire space, every continuous
topologically transitive self-map is point-transitive. -/
theorem IsTopologicallyTransitive.isPointTransitive [SecondCountableTopology X] [BaireSpace X]
    [Nonempty X] {f : X → X} (h : IsTopologicallyTransitive f) (hf : Continuous f) :
    IsPointTransitive f := by
  let B := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ hu ↦ hu.1
  have : Countable B := hB.to_subtype
  have hres : (⋂ b : B, ⋃ n : ℕ, f^[n] ⁻¹' b.val) ∈ residual X := by
    refine countable_iInter_mem.mpr fun b ↦ residual_of_dense_open
      (isOpen_iUnion fun n ↦
        ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1).preimage (hf.iterate n))
      ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun V hV hVne ↦ ?_)
    obtain ⟨n, y, hyV, hyb⟩ := (isTopologicallyTransitive_iff_preimage.mp h) V b.val
      ((TopologicalSpace.isBasis_countableBasis X).isOpen hV) hVne
      ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1) b.property.2
    exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨n, hyb⟩⟩
  obtain ⟨x, hx⟩ := (dense_of_mem_residual hres).nonempty
  refine isPointTransitive_iff.mpr ⟨x, isTransitivePoint_iff.mpr
    ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun U hU hUne ↦ ?_)⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx ⟨U, hU, hUne⟩)
  exact ⟨f^[n] x, hn, ⟨n, rfl⟩⟩

/-- On a compact Hausdorff space, every continuous topologically transitive self-map is
surjective. -/
theorem IsTopologicallyTransitive.surjective [CompactSpace X] [T2Space X]
    {f : X → X} (h : IsTopologicallyTransitive f) (hf : Continuous f) : Surjective f := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact fun y ↦ ⟨y, Subsingleton.elim _ _⟩
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf).isClosed
  suffices hdense : Dense (Set.range f) by
    rw [← Set.range_eq_univ]; exact hclosed.closure_eq ▸ hdense.closure_eq
  rw [dense_iff_inter_open]; intro V hV ⟨v, hvV⟩; obtain ⟨w, hwv⟩ := exists_ne v
  obtain ⟨U₁, U₂, hU₁, hU₂, hwU₁, hvU₂, hdisj⟩ := t2_separation hwv
  obtain ⟨n, z, ⟨u, huU₁, rfl⟩, hzV, hzU₂⟩ :=
    (isTopologicallyTransitive_iff.mp h) U₁ (V ∩ U₂) hU₁ ⟨w, hwU₁⟩ (hV.inter hU₂) ⟨v, hvV, hvU₂⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact False.elim (Set.disjoint_left.mp hdisj huU₁ hzU₂)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Function.iterate_succ_apply'] at hzV
    exact ⟨f (f^[k] u), hzV, ⟨f^[k] u, rfl⟩⟩

end Transitivity

end ExpandingAndShadowing

/-! ### Sharp expansion scales, shadowing, and transitivity of `circleMulMap` -/

section CircleMulExpansion

/-- For $m \ge 2$ and $0 < \xi \le 1 / (2 m)$, `circleMulMap m` is ball-expanding with rate $m$. -/
theorem isExpandingOnBalls_circleMulMap {m : ℕ} (hm : 2 ≤ m) {ξ : ℝ}
    (hξ₀ : 0 < ξ) (hξ : ξ ≤ 1 / (2 * (m : ℝ))) :
    IsExpandingOnBalls (circleMulMap m) ξ m :=
  ⟨hξ₀, by exact_mod_cast hm,
    fun x y hxy ↦ (dist_circleMulMap_eq_of_le (by omega) (hxy.trans hξ)).symm.le,
    fun x ↦ (isOpenEmbedding_domRestrict_ball_circleMulMap (by omega) hξ x).isEmbedding⟩

/-- For $m \ge 2$, `circleMulMap m` is expanding on balls at $\xi = 1 / (2 m)$ with factor $m$. -/
theorem isExpandingOnBalls_circleMulMap_inv_two_mul {m : ℕ} (hm : 2 ≤ m) :
    IsExpandingOnBalls (circleMulMap m) (1 / (2 * (m : ℝ))) m :=
  isExpandingOnBalls_circleMulMap hm (by positivity) le_rfl

/-- Exact scale characterization for `IsExpandingOnBalls` on `circleMulMap m` ($m \ge 2$):
expansion with factor $m$ holds at scale $\xi$ if and only if $0 < \xi \le 1 / (2 m)$. -/
theorem isExpandingOnBalls_circleMulMap_iff {m : ℕ} (hm : 2 ≤ m) {ξ : ℝ} :
    IsExpandingOnBalls (circleMulMap m) ξ m ↔ 0 < ξ ∧ ξ ≤ 1 / (2 * (m : ℝ)) := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hξ₀, hξ⟩ ↦ isExpandingOnBalls_circleMulMap hm hξ₀ hξ⟩
  by_contra hgt
  have hinj : InjOn (circleMulMap m) (Metric.ball (0 : UnitAddCircle) ξ) :=
    Set.injOn_iff_injective.mpr (h.2.2.2 0).injective
  exact not_injOn_circleMulMap_ball_of_gt hm (not_le.mp hgt) 0 hinj

/-- For $m \ge 2$ and $0 < \xi \le 1 / (4 m)$, `circleMulMap m` is distance-expanding at $\xi$. -/
theorem isDistanceExpandingAtScale_circleMulMap {m : ℕ} (hm : 2 ≤ m) {ξ : ℝ}
    (hξ₀ : 0 < ξ) (hξ : ξ ≤ 1 / (4 * (m : ℝ))) :
    IsDistanceExpandingAtScale (circleMulMap m) ξ m := by
  refine ⟨hξ₀, by exact_mod_cast hm, fun x y hxy ↦ ?_⟩
  have hle : dist x y ≤ 1 / (2 * (m : ℝ)) :=
    hxy.le.trans (by linarith [show 2 * (1 / (4 * (m : ℝ))) = 1 / (2 * (m : ℝ)) by ring])
  exact (dist_circleMulMap_eq_of_le (by omega) hle).symm.le

/-- For $m \ge 2$, `circleMulMap m` is distance-expanding at $\xi = 1 / (4 m)$ with factor $m$. -/
theorem isDistanceExpandingAtScale_circleMulMap_inv_four_mul {m : ℕ} (hm : 2 ≤ m) :
    IsDistanceExpandingAtScale (circleMulMap m) (1 / (4 * (m : ℝ))) m :=
  isDistanceExpandingAtScale_circleMulMap hm (by positivity) le_rfl

private lemma dist_zero_coe_of_pos_le_half {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ 1 / 2) :
    dist (0 : UnitAddCircle) (r : UnitAddCircle) = r := by
  rw [← AddCircle.coe_zero, UnitAddCircle.dist_coe_eq_abs_of_le_half
    (by rw [zero_sub, abs_neg, abs_of_pos hr₀]; exact hr), zero_sub, abs_neg, abs_of_pos hr₀]

/-- Exact scale characterization for `IsDistanceExpandingAtScale` on `circleMulMap m` ($m \ge 2$):
distance expansion with factor $m$ holds at scale $\xi$ if and only if $0 < \xi \le 1 / (4 m)$. -/
theorem isDistanceExpandingAtScale_circleMulMap_iff {m : ℕ} (hm : 2 ≤ m) {ξ : ℝ} :
    IsDistanceExpandingAtScale (circleMulMap m) ξ m ↔ 0 < ξ ∧ ξ ≤ 1 / (4 * (m : ℝ)) := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hξ₀, hξ⟩ ↦ isDistanceExpandingAtScale_circleMulMap hm hξ₀ hξ⟩
  by_contra hgt; replace hgt : 1 / (4 * (m : ℝ)) < ξ := not_le.mp hgt
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m_le : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2ξ_gt : 1 / (2 * (m : ℝ)) < 2 * ξ := by
    linarith [show 2 * (1 / (4 * (m : ℝ))) = 1 / (2 * (m : ℝ)) by ring]
  let r : ℝ := min ((1 / (2 * (m : ℝ)) + 2 * ξ) / 2) (3 / 8)
  have hr_gt : 1 / (2 * (m : ℝ)) < r := lt_min (by linarith) (by linarith)
  have hr_lt_2ξ : r < 2 * ξ := (min_le_left _ _).trans_lt (by linarith)
  have hdist_r : dist (0 : UnitAddCircle) (r : UnitAddCircle) = r :=
    dist_zero_coe_of_pos_le_half ((by positivity : (0 : ℝ) < 1 / (2 * (m : ℝ))).trans hr_gt)
      ((min_le_right _ _).trans (by norm_num))
  have hexp := h.2.2 0 (r : UnitAddCircle) (hdist_r.trans_lt hr_lt_2ξ)
  have hlt := dist_circleMulMap_lt_of_gt (by omega)
    (x := 0) (y := (r : UnitAddCircle)) (hdist_r.symm ▸ hr_gt)
  linarith

/-- `circleMulMap 0` is not distance-expanding at any scale $\xi$ or rate $\lambda$. -/
theorem not_isDistanceExpandingAtScale_circleMulMap_zero (ξ lam : ℝ) :
    ¬ IsDistanceExpandingAtScale (circleMulMap 0) ξ lam := by
  rintro ⟨hξ, hlam, hexp⟩; let r : ℝ := min ξ (1 / 4)
  have hr_pos : 0 < r := lt_min hξ (by norm_num)
  have hdist := dist_zero_coe_of_pos_le_half hr_pos ((min_le_right _ _).trans (by norm_num))
  have hle := hexp 0 (r : UnitAddCircle) (hdist.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  simp only [circleMulMap_apply, zero_nsmul, dist_self, hdist] at hle; nlinarith

/-- `circleMulMap 1` is not distance-expanding at any scale $\xi$ or rate $\lambda$. -/
theorem not_isDistanceExpandingAtScale_circleMulMap_one (ξ lam : ℝ) :
    ¬ IsDistanceExpandingAtScale (circleMulMap 1) ξ lam := by
  rintro ⟨hξ, hlam, hexp⟩; let r : ℝ := min ξ (1 / 4)
  have hr_pos : 0 < r := lt_min hξ (by norm_num)
  have hdist := dist_zero_coe_of_pos_le_half hr_pos ((min_le_right _ _).trans (by norm_num))
  have hle := hexp 0 (r : UnitAddCircle) (hdist.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  simp only [circleMulMap_apply, one_nsmul, hdist] at hle; nlinarith

/-- Non-expansion witness at $m = 0$ for `IsExpandingOnBalls`. -/
theorem not_isExpandingOnBalls_circleMulMap_zero (ξ lam : ℝ) :
    ¬ IsExpandingOnBalls (circleMulMap 0) ξ lam := fun h ↦
  not_isDistanceExpandingAtScale_circleMulMap_zero (ξ / 2) lam h.isDistanceExpandingAtScale_half

/-- Non-expansion witness at $m = 1$ for `IsExpandingOnBalls`. -/
theorem not_isExpandingOnBalls_circleMulMap_one (ξ lam : ℝ) :
    ¬ IsExpandingOnBalls (circleMulMap 1) ξ lam := fun h ↦
  not_isDistanceExpandingAtScale_circleMulMap_one (ξ / 2) lam h.isDistanceExpandingAtScale_half

/-- For every $m \ge 2$, `circleMulMap m` is positively expansive at scale $1 / (4 m)$. -/
theorem isPositivelyExpansiveWith_circleMulMap {m : ℕ} (hm : 2 ≤ m) :
    IsPositivelyExpansiveWith (1 / (4 * (m : ℝ))) (circleMulMap m) :=
  (isDistanceExpandingAtScale_circleMulMap_inv_four_mul hm).isPositivelyExpansiveWith

/-- For every $m \ge 2$, `circleMulMap m` is positively expansive on `UnitAddCircle`. -/
theorem isPositivelyExpansive_circleMulMap {m : ℕ} (hm : 2 ≤ m) :
    IsPositivelyExpansive (circleMulMap m) :=
  isPositivelyExpansive_iff.mpr ⟨1 / (4 * (m : ℝ)), isPositivelyExpansiveWith_circleMulMap hm⟩

/-- For every $m \ge 2$, `circleMulMap m` satisfies the Anosov--Bowen shadowing property. -/
theorem hasShadowingProperty_circleMulMap {m : ℕ} (hm : 2 ≤ m) :
    HasShadowingProperty (circleMulMap m) :=
  (isDistanceExpandingAtScale_circleMulMap_inv_four_mul hm).hasShadowingProperty
    (continuous_circleMulMap m) (isOpenMap_circleMulMap (by omega))

/-- Negative witness: `circleMulMap 1` (the identity map on `UnitAddCircle`) does not satisfy
`HasShadowingProperty`. -/
theorem not_hasShadowingProperty_circleMulMap_one : ¬ HasShadowingProperty (circleMulMap 1) := by
  intro h
  obtain ⟨δ, hδ, hsh⟩ := (hasShadowingProperty_iff.mp h) (1 / 4) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let s : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 2 := by
    dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs_lt : s < δ := by
    have : 2 * s = 1 / ((k : ℝ) + 1) := by dsimp only [s]; field_simp
    linarith
  let x : ℕ → UnitAddCircle := fun n ↦ (((n : ℝ) * s : ℝ) : UnitAddCircle)
  have hpo : IsPseudoOrbit (circleMulMap 1) δ x := fun n ↦ by
    have hdiff : |(n : ℝ) * s - ((n + 1 : ℕ) : ℝ) * s| = s := by
      push_cast; rw [show (n : ℝ) * s - ((n : ℝ) + 1) * s = -s by ring, abs_neg, abs_of_pos hs_pos]
    simp only [x, circleMulMap_apply, one_smul]
    exact (UnitAddCircle.dist_coe_eq_abs_of_le_half (hdiff.le.trans hs_le)).trans_lt
      (hdiff.trans_lt hs_lt)
  obtain ⟨y, hy⟩ := hsh x hpo
  have hy0 : dist y (x 0) < 1 / 4 := by simpa using hy 0
  have hyk : dist y (x (k + 1)) < 1 / 4 := by
    simpa [show (circleMulMap 1)^[k + 1] y = y by simp] using hy (k + 1)
  have hx0 : x 0 = ((0 : ℝ) : UnitAddCircle) := by simp [x]
  have hxk : x (k + 1) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    dsimp only [x, s]; congr 1; push_cast; field_simp
  have hdist : dist (x 0) (x (k + 1)) = 1 / 2 := by
    rw [hx0, hxk, UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]; norm_num
  linarith [dist_triangle_left (x 0) (x (k + 1)) y]

/-- Negative witness on `UnitAddCircle`: jumping from $0$ to $1 / 2$ fails to be a
$\delta$-pseudo-orbit of `circleMulMap m` whenever $\delta \le 1 / 2$. -/
theorem not_isPseudoOrbit_circleMulMap {m : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    ¬ IsPseudoOrbit (circleMulMap m) δ
      (fun n ↦ if n = 0 then (0 : UnitAddCircle) else ((1 / 2 : ℝ) : UnitAddCircle)) := fun h ↦ by
  have h0 := (isPseudoOrbit_iff.mp h) 0
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, circleMulMap_zero] at h0
  have hdist : dist ((0 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]; norm_num
  change dist ((0 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) < δ at h0
  linarith

/-- Negative witness on `UnitAddCircle`: the point $0$ does not $\varepsilon$-shadow the constant
sequence at $1 / 2$ under `circleMulMap m` whenever $\varepsilon \le 1 / 2$. -/
theorem not_shadows_circleMulMap_zero_half {m : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ¬ Shadows (circleMulMap m) ε (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) 0 := fun h ↦ by
  have h0 := (shadows_iff.mp h) 0
  simp only [Function.iterate_zero, id_eq] at h0
  have hdist : dist ((0 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]; norm_num
  change dist ((0 : ℝ) : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) < ε at h0
  linarith

/-- Topological exactness of `circleMulMap m` ($m \ge 2$): every nonempty open $U$ satisfies
$E_m^n(U) = \mathbb{S}$ for some $n \ge 1$. -/
theorem exists_iterate_circleMulMap_image_eq_univ {m : ℕ} (hm : 2 ≤ m) {U : Set UnitAddCircle}
    (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ n ≥ 1, (circleMulMap m)^[n] '' U = Set.univ := by
  obtain ⟨z, hzU⟩ := hUne; induction z using QuotientAddGroup.induction_on with | H x₀ =>
  have hpre : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' U) := hU.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre x₀ hzU
  have hsub_U : circleIoo (x₀ - ε) (x₀ + ε) ⊆ U := by
    intro w hw
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_circleIoo_iff _ _ w).mp hw
    exact hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
  have hm1 : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm; have hm_pos : (0 : ℝ) < m := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 2 * ε)
    (inv_lt_one_of_one_lt₀ hm1)
  let n : ℕ := k + 1; have hn_lt : ((m : ℝ)⁻¹) ^ n < 2 * ε :=
    (pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr hm_pos) (inv_lt_one_of_one_lt₀ hm1)
      (Nat.lt_succ_self k)).trans hk
  have hlen : 1 < ((m ^ n : ℕ) : ℝ) * (x₀ + ε) - ((m ^ n : ℕ) : ℝ) * (x₀ - ε) := by
    rw [inv_pow] at hn_lt
    rw [show ((m ^ n : ℕ) : ℝ) * (x₀ + ε) - ((m ^ n : ℕ) : ℝ) * (x₀ - ε) =
        (m : ℝ) ^ n * (2 * ε) by push_cast; ring]
    exact (inv_lt_iff_one_lt_mul₀' (pow_pos hm_pos n)).mp hn_lt
  refine ⟨n, Nat.le_add_left 1 k, eq_univ_of_subset (image_mono hsub_U) ?_⟩
  rw [circleMulMap_iterate, image_circleMulMap_circleIoo (Nat.one_le_pow n m (by omega))]
  exact circleIoo_eq_univ_of_one_lt hlen

/-- For every $m \ge 2$, `circleMulMap m` is topologically transitive on `UnitAddCircle`. -/
theorem isTopologicallyTransitive_circleMulMap {m : ℕ} (hm : 2 ≤ m) :
    IsTopologicallyTransitive (circleMulMap m) :=
  isTopologicallyTransitive_iff.mpr fun U V hU hUne _ hVne ↦
    let ⟨n, _, huniv⟩ := exists_iterate_circleMulMap_image_eq_univ hm hU hUne
    ⟨n, by rwa [huniv, univ_inter]⟩

/-- For every $m \ge 2$, `circleMulMap m` is point-transitive on `UnitAddCircle`. -/
theorem isPointTransitive_circleMulMap {m : ℕ} (hm : 2 ≤ m) :
    IsPointTransitive (circleMulMap m) :=
  (isTopologicallyTransitive_circleMulMap hm).isPointTransitive (continuous_circleMulMap m)

/-- Negative witness: `circleMulMap 0` is not topologically transitive on `UnitAddCircle`. -/
theorem not_isTopologicallyTransitive_circleMulMap_zero :
    ¬ IsTopologicallyTransitive (circleMulMap 0) :=
  fun h ↦ not_surjective_circleMulMap_zero (h.surjective (continuous_circleMulMap 0))

/-- Negative witness: `circleMulMap 1` is not topologically transitive on `UnitAddCircle`. -/
theorem not_isTopologicallyTransitive_circleMulMap_one :
    ¬ IsTopologicallyTransitive (circleMulMap 1) := fun h ↦ by
  obtain ⟨n, z, ⟨x, hxU, hnx⟩, hzV⟩ :=
    (isTopologicallyTransitive_iff.mp h) (circleIoo 0 (1 / 4)) (circleIoo (1 / 2) (3 / 4))
      (isOpen_circleIoo _ _) (circleIoo_nonempty (by norm_num))
      (isOpen_circleIoo _ _) (circleIoo_nonempty (by norm_num))
  obtain ⟨u, hu, hux⟩ := (mem_circleIoo_iff 0 (1 / 4) x).mp hxU
  obtain ⟨v, hv, hvx⟩ := (mem_circleIoo_iff (1 / 2) (3 / 4) z).mp hzV
  rw [show (circleMulMap 1)^[n] x = x by simp] at hnx; subst hnx
  have huv := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := (1 : ℝ))
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩).mp
    (hux.trans hvx.symm)
  linarith [hu.2, hv.1]

end CircleMulExpansion

end Dynamics
