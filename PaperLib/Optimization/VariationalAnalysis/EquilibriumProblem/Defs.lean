module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Equilibrium Problems and Variational Inequalities

Foundational definitions, dual-monotonicity bridges, Minty's lemma, closedness and convexity of
solution sets, and nontrivial positive and hypothesis-sharpness witnesses for scalar equilibrium
problems and Stampacchia variational inequalities on real topological vector spaces and normed
spaces:
$$\text{Find } x \in C \text{ such that } f(x, y) \ge 0 \quad \forall y \in C.$$

## Main declarations

- `PaperLib.Optimization.IsEquilibriumBifunction`,
  `PaperLib.Optimization.isEquilibriumBifunction_def`,
  `PaperLib.Optimization.isEquilibriumBifunction_iff`,
  `PaperLib.Optimization.isEquilibriumBifunction_zero`,
  `PaperLib.Optimization.IsEquilibriumBifunction.eventually_le_of_pos`,
  `PaperLib.Optimization.IsEquilibriumBifunction.of_continuousOn_left`,
  `PaperLib.Optimization.IsEquilibriumBifunction.add`,
  `PaperLib.Optimization.IsEquilibriumBifunction.smul`:
  Blum–Oettli equilibrium bifunctions (A1)–(A4) with `EReal`-valued `limsup` formulation of upper
  hemicontinuity along segments, positive-slack eventual bounds, continuity sufficiency, and
  conic-linear closure.
- `PaperLib.Optimization.equilibriumSet`, `PaperLib.Optimization.variationalInequalitySet`,
  `PaperLib.Optimization.IsDualMonotoneOn`, with `_def` and membership/unfolding lemmas,
  subset inclusions, and zero-map specializations.
- `PaperLib.Optimization.viBifunction`, `PaperLib.Optimization.equilibriumSet_viBifunction`,
  `PaperLib.Optimization.isEquilibriumBifunction_viBifunction`,
  `PaperLib.Optimization.viBifunction_toDualMap`,
  `PaperLib.Optimization.mem_variationalInequalitySet_toDualMap_iff`,
  `PaperLib.Optimization.variationalInequalitySet_toDualMap_eq`,
  `PaperLib.Optimization.isDualMonotoneOn_toDualMap_iff`,
  `PaperLib.Optimization.isEquilibriumBifunction_viBifunction_of_isMonotoneOperatorOn`,
  `PaperLib.Optimization.viBifunction_comp_toDual`,
  `PaperLib.Optimization.mem_variationalInequalitySet_comp_toDual_iff_isVariationalInequalitySol`,
  `PaperLib.Optimization.variationalInequalitySet_comp_toDual_eq`,
  `PaperLib.Optimization.isDualMonotoneOn_comp_toDual_iff_isMonotoneOperatorOn`:
  reduction of Stampacchia variational inequalities for dual-valued monotone continuous operators to
  Blum–Oettli equilibrium problems, and bridges to `GameTheory.IsVariationalInequalitySol` and
  `GameTheory.IsMonotoneOperatorOn` via `InnerProductSpace.toDualMap ℝ E` and
  `InnerProductSpace.toDual ℝ E`.
- `PaperLib.Optimization.mem_equilibriumSet_iff_forall_le_zero`,
  `PaperLib.Optimization.equilibriumSet_eq_iInter_minty`,
  `PaperLib.Optimization.isClosed_equilibriumSet`,
  `PaperLib.Optimization.convex_equilibriumSet`,
  `PaperLib.Optimization.isClosed_variationalInequalitySet`,
  `PaperLib.Optimization.convex_variationalInequalitySet`,
  `PaperLib.Optimization.mem_variationalInequalitySet_iff_minty`: Minty's equivalence lemma and
  closedness and convexity of equilibrium and variational inequality solution sets.
- `PaperLib.Optimization.isEquilibriumBifunction_Ici_mul_sub`,
  `PaperLib.Optimization.equilibriumSet_Ici_mul_sub`,
  `PaperLib.Optimization.variationalInequalitySet_pair_zero_not_convex`,
  `PaperLib.Optimization.exists_minty_notMem_variationalInequalitySet_nonconvex`,
  `PaperLib.Optimization.exists_minty_notMem_equilibriumSet_without_limsup_le`,
  `PaperLib.Optimization.exists_equilibriumSet_not_minty_without_mono_add_le`,
  `PaperLib.Optimization.exists_minty_notMem_equilibriumSet_without_convexOn`: positive witness on
  `[0, ∞)` and sharpness counterexamples when convexity of `C`, condition `(A3)`, condition
  `(A2)`, or condition `(A4)` convexity is dropped.

## References

- E. Blum and W. Oettli, *From optimization and variational inequalities to equilibrium problems*,
  Mathematics Student 63 (1994), 123–145.
- D. S. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Society for Industrial and Applied Mathematics, 2000,
  doi:10.1137/1.9780898719451.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, doi:10.1007/b97544.
- A. Tada and W. Takahashi, *Weak and strong convergence theorems for a nonexpansive mapping and an
  equilibrium problem*, Journal of Optimization Theory and Applications 133 (2007), 359–370,
  doi:10.1007/s10957-007-9187-z.
- S. Takahashi and W. Takahashi, *Strong convergence theorem for a generalized equilibrium problem
  and a nonexpansive mapping in a Hilbert space*, Nonlinear Analysis 69 (2008), 1025–1033,
  doi:10.1016/j.na.2008.02.042.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
* Markjoe O. Uba, *A viscosity-Halpern hybrid scheme for countable families of equilibrium and
  variational inequality problems*, arXiv:2606.03088 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Equilibrium Bifunctions (A1)–(A4) -/

section EquilibriumBifunctions

variable {E : Type*}

/-- A bifunction $f : E \to E \to \mathbb{R}$ is an *equilibrium bifunction* (Blum–Oettli
conditions `(A1)`–`(A4)`) on $C \subseteq E$ if:
- `(A1)` $f(x, x) = 0$ for all $x \in C$;
- `(A2)` $f(x, y) + f(y, x) \le 0$ for all $x, y \in C$;
- `(A3)` $\limsup_{t \to 0^+} f(t z + (1 - t) x, y) \le f(x, y)$ in `EReal` for all
  $x, y, z \in C$;
- `(A4)` $y \mapsto f(x, y)$ is convex and lower semicontinuous on $C$ for all $x \in C$. -/
@[expose]
def IsEquilibriumBifunction [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) (f : E → E → ℝ) : Prop :=
  (∀ x ∈ C, f x x = 0) ∧
  (∀ x ∈ C, ∀ y ∈ C, f x y + f y x ≤ 0) ∧
  (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
    Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≤ (f x y : EReal)) ∧
  (∀ x ∈ C, ConvexOn ℝ C (f x)) ∧
  (∀ x ∈ C, LowerSemicontinuousOn (f x) C)

/-- Definitional unfolding of `PaperLib.Optimization.IsEquilibriumBifunction`. -/
lemma isEquilibriumBifunction_def [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) (f : E → E → ℝ) :
    IsEquilibriumBifunction C f ↔
      (∀ x ∈ C, f x x = 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, f x y + f y x ≤ 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≤
          (f x y : EReal)) ∧
      (∀ x ∈ C, ConvexOn ℝ C (f x)) ∧
      (∀ x ∈ C, LowerSemicontinuousOn (f x) C) :=
  Iff.rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsEquilibriumBifunction`. -/
@[grind =]
lemma isEquilibriumBifunction_iff [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → E → ℝ} :
    IsEquilibriumBifunction C f ↔
      (∀ x ∈ C, f x x = 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, f x y + f y x ≤ 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≤
          (f x y : EReal)) ∧
      (∀ x ∈ C, ConvexOn ℝ C (f x)) ∧
      (∀ x ∈ C, LowerSemicontinuousOn (f x) C) :=
  Iff.rfl

section Projections

variable [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] {C : Set E} {f : E → E → ℝ}

/-- Condition `(A1)`: diagonal vanishing $f(x, x) = 0$ on $C$. -/
lemma IsEquilibriumBifunction.self_eq_zero (hf : IsEquilibriumBifunction C f)
    {x : E} (hx : x ∈ C) : f x x = 0 :=
  hf.1 x hx

/-- Condition `(A2)`: monotonicity $f(x, y) + f(y, x) \le 0$ on $C$. -/
lemma IsEquilibriumBifunction.mono_add_le (hf : IsEquilibriumBifunction C f)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) : f x y + f y x ≤ 0 :=
  hf.2.1 x hx y hy

/-- Condition `(A3)`: upper hemicontinuity along segments in the first argument. -/
lemma IsEquilibriumBifunction.limsup_le (hf : IsEquilibriumBifunction C f)
    {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≤ (f x y : EReal) :=
  hf.2.2.1 x hx y hy z hz

/-- Condition `(A4a)`: convexity of $y \mapsto f(x, y)$ on $C$. -/
lemma IsEquilibriumBifunction.convexOn (hf : IsEquilibriumBifunction C f)
    {x : E} (hx : x ∈ C) : ConvexOn ℝ C (f x) :=
  hf.2.2.2.1 x hx

/-- Condition `(A4b)`: lower semicontinuity of $y \mapsto f(x, y)$ on $C$. -/
lemma IsEquilibriumBifunction.lowerSemicontinuousOn (hf : IsEquilibriumBifunction C f)
    {x : E} (hx : x ∈ C) : LowerSemicontinuousOn (f x) C :=
  hf.2.2.2.2 x hx

/-- Any domain $C$ supporting an equilibrium bifunction is convex. -/
lemma IsEquilibriumBifunction.convex (hf : IsEquilibriumBifunction C f) : Convex ℝ C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact convex_empty
  · exact (hf.convexOn hx).1

/-- Any strict upper bound on $f(x, y)$ persists eventually as $t \to 0^+$ along the segment
$t z + (1 - t) x$. -/
theorem IsEquilibriumBifunction.eventually_lt_of_lt (hf : IsEquilibriumBifunction C f)
    {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) {r : ℝ} (hr : f x y < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • z + (1 - t) • x) y < r := by
  have hlt : Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) <
      (r : EReal) :=
    (hf.limsup_le hx hy hz).trans_lt (EReal.coe_lt_coe_iff.mpr hr)
  exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht

/-- Positive-slack consequence of `(A3)`: for any $\varepsilon > 0$ and $x, y, z \in C$,
$f(t z + (1 - t) x, y) \le f(x, y) + \varepsilon$ holds eventually as $t \to 0^+$. -/
theorem IsEquilibriumBifunction.eventually_le_of_pos (hf : IsEquilibriumBifunction C f)
    {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • z + (1 - t) • x) y ≤ f x y + ε :=
  (hf.eventually_lt_of_lt hx hy hz (lt_add_of_pos_right _ hε)).mono fun _ h ↦ h.le

end Projections

/-- Every bifunction is vacuously an equilibrium bifunction on the empty set. -/
@[simp]
lemma isEquilibriumBifunction_empty [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (f : E → E → ℝ) : IsEquilibriumBifunction (∅ : Set E) f :=
  ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h,
    fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- The identically zero bifunction is an equilibrium bifunction on any convex set $C$. -/
lemma isEquilibriumBifunction_zero [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) :
    IsEquilibriumBifunction C (0 : E → E → ℝ) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ ?_,
    fun _ _ ↦ convexOn_const 0 hC, fun _ _ ↦ lowerSemicontinuousOn_const⟩
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  simp

/-- Sufficient condition for `(A1)`–`(A4)`: if `f` satisfies `(A1)`, `(A2)`, `(A4)`, and
`x ↦ f x y` is continuous on `C` for every `y ∈ C`, then `IsEquilibriumBifunction C f`. -/
theorem IsEquilibriumBifunction.of_continuousOn_left [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] {C : Set E} {f : E → E → ℝ}
    (hself : ∀ x ∈ C, f x x = 0) (hmono : ∀ x ∈ C, ∀ y ∈ C, f x y + f y x ≤ 0)
    (hcont : ∀ y ∈ C, ContinuousOn (fun x ↦ f x y) C)
    (hconv : ∀ x ∈ C, ConvexOn ℝ C (f x))
    (hlsc : ∀ x ∈ C, LowerSemicontinuousOn (f x) C) :
    IsEquilibriumBifunction C f := by
  refine ⟨hself, hmono, fun x hx y hy z hz ↦ ?_, hconv, hlsc⟩
  have hC : Convex ℝ C := (hconv x hx).1
  let γ : ℝ → E := fun t ↦ t • z + (1 - t) • x
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hγ_zero : γ 0 = x := by simp [γ]
  have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    (hγ_zero ▸ hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hγ_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ C := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hC hz hx ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
  have hγ_within : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[C] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_tendsto, hγ_mem⟩
  have hf_tendsto : Tendsto (fun t : ℝ ↦ f (γ t) y) (𝓝[>] (0 : ℝ)) (𝓝 (f x y)) :=
    ((hcont y hy) x hx).tendsto.comp hγ_within
  have hereal_tendsto :
      Tendsto (fun t : ℝ ↦ (f (γ t) y : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (f x y : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hf_tendsto
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  exact hereal_tendsto.limsup_eq.le

/-- Pointwise sum of two equilibrium bifunctions on `C` is an equilibrium bifunction on `C`. -/
theorem IsEquilibriumBifunction.add [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f g : E → E → ℝ}
    (hf : IsEquilibriumBifunction C f) (hg : IsEquilibriumBifunction C g) :
    IsEquilibriumBifunction C (f + g) := by
  refine ⟨fun x hx ↦ by simp [hf.self_eq_zero hx, hg.self_eq_zero hx],
    fun x hx y hy ↦ ?_, fun x hx y hy z hz ↦ ?_,
    fun x hx ↦ (hf.convexOn hx).add (hg.convexOn hx),
    fun x hx ↦ (hf.lowerSemicontinuousOn hx).add (hg.lowerSemicontinuousOn hx)⟩
  · have h1 := hf.mono_add_le hx hy
    have h2 := hg.mono_add_le hx hy
    simp only [Pi.add_apply]
    linarith
  · have hf_lim := hf.limsup_le hx hy hz
    have hg_lim := hg.limsup_le hx hy hz
    have hf_ne : Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≠ ⊤ :=
      (hf_lim.trans_lt (EReal.coe_lt_top _)).ne
    have hg_ne : Filter.limsup (fun t : ℝ ↦ (g (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≠ ⊤ :=
      (hg_lim.trans_lt (EReal.coe_lt_top _)).ne
    calc Filter.limsup (fun t : ℝ ↦ (((f + g) (t • z + (1 - t) • x) y : ℝ) : EReal)) (𝓝[>] 0)
        ≤ Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) +
            Filter.limsup (fun t : ℝ ↦ (g (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) :=
          EReal.limsup_add_le (Or.inr hg_ne) (Or.inl hf_ne)
      _ ≤ (f x y : EReal) + (g x y : EReal) := add_le_add hf_lim hg_lim
      _ = (((f + g) x y : ℝ) : EReal) := by simp

/-- Scaling an equilibrium bifunction on `C` by a nonnegative scalar preserves the equilibrium
bifunction conditions. -/
theorem IsEquilibriumBifunction.smul [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : IsEquilibriumBifunction C f) :
    IsEquilibriumBifunction C (fun x y ↦ c * f x y) := by
  refine ⟨fun x hx ↦ by simp [hf.self_eq_zero hx], fun x hx y hy ↦ ?_,
    fun x hx y hy z hz ↦ ?_, fun x hx ↦ (hf.convexOn hx).smul hc, fun x hx ↦ ?_⟩
  · have hmono := hf.mono_add_le hx hy
    nlinarith
  · have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    have hmul : (fun t : ℝ ↦ ((c * f (t • z + (1 - t) • x) y : ℝ) : EReal)) =
        fun t : ℝ ↦ (c : EReal) * (f (t • z + (1 - t) • x) y : EReal) := by
      ext t; simp [EReal.coe_mul]
    rw [hmul, EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc)
      (EReal.coe_ne_top c)]
    simpa [EReal.coe_mul] using mul_le_mul_of_nonneg_left (hf.limsup_le hx hy hz)
      (EReal.coe_nonneg.mpr hc)
  · exact (continuous_const_mul c).comp_lowerSemicontinuousOn
      (hf.lowerSemicontinuousOn hx) (monotone_mul_left_of_nonneg hc)

end EquilibriumBifunctions

/-! ### Equilibrium Solution Sets, Variational Inequalities, and Dual Monotonicity -/

section SolutionSets

variable {E : Type*}

/-- The solution set of the equilibrium problem $\mathrm{EP}(C, f)$:
$\{x \in C \mid \forall y \in C,\; 0 \le f(x, y)\}$. -/
@[expose]
def equilibriumSet (C : Set E) (f : E → E → ℝ) : Set E :=
  {x ∈ C | ∀ y ∈ C, 0 ≤ f x y}

/-- Definitional unfolding of `PaperLib.Optimization.equilibriumSet`. -/
lemma equilibriumSet_def (C : Set E) (f : E → E → ℝ) :
    equilibriumSet C f = {x ∈ C | ∀ y ∈ C, 0 ≤ f x y} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.equilibriumSet`. -/
@[grind =]
lemma mem_equilibriumSet_iff {C : Set E} {f : E → E → ℝ} {x : E} :
    x ∈ equilibriumSet C f ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ f x y :=
  Iff.rfl

/-- Every equilibrium point of `f` on `C` belongs to `C`. -/
lemma equilibriumSet_subset (C : Set E) (f : E → E → ℝ) :
    equilibriumSet C f ⊆ C :=
  fun _ hx ↦ hx.1

/-- On the empty domain, `equilibriumSet` is empty. -/
@[simp]
lemma equilibriumSet_empty (f : E → E → ℝ) :
    equilibriumSet (∅ : Set E) f = ∅ := by
  ext x; simp [mem_equilibriumSet_iff]

/-- Every point of `C` is a solution of the zero equilibrium problem. -/
@[simp]
lemma equilibriumSet_zero (C : Set E) :
    equilibriumSet C (0 : E → E → ℝ) = C := by
  ext x; simp [mem_equilibriumSet_iff]

/-- The solution set of the Stampacchia variational inequality $\mathrm{VI}(C, A)$ for a
dual-valued operator $A : E \to E^*$:
$\{x \in C \mid \forall y \in C,\; 0 \le A(x)(y - x)\}$. -/
@[expose]
def variationalInequalitySet [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (C : Set E) (A : E → StrongDual ℝ E) : Set E :=
  {x ∈ C | ∀ y ∈ C, 0 ≤ A x (y - x)}

/-- Definitional unfolding of `PaperLib.Optimization.variationalInequalitySet`. -/
lemma variationalInequalitySet_def [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (C : Set E) (A : E → StrongDual ℝ E) :
    variationalInequalitySet C A = {x ∈ C | ∀ y ∈ C, 0 ≤ A x (y - x)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.variationalInequalitySet`. -/
@[grind =]
lemma mem_variationalInequalitySet_iff [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {C : Set E} {A : E → StrongDual ℝ E} {x : E} :
    x ∈ variationalInequalitySet C A ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ A x (y - x) :=
  Iff.rfl

/-- Every solution of `VI(C, A)` belongs to `C`. -/
lemma variationalInequalitySet_subset [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (C : Set E) (A : E → StrongDual ℝ E) :
    variationalInequalitySet C A ⊆ C :=
  fun _ hx ↦ hx.1

/-- On the empty domain, `variationalInequalitySet` is empty. -/
@[simp]
lemma variationalInequalitySet_empty [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (A : E → StrongDual ℝ E) :
    variationalInequalitySet (∅ : Set E) A = ∅ := by
  ext x; simp [mem_variationalInequalitySet_iff]

/-- Every point of `C` solves the variational inequality for the zero operator. -/
@[simp]
lemma variationalInequalitySet_zero [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (C : Set E) :
    variationalInequalitySet C (0 : E → StrongDual ℝ E) = C := by
  ext x; simp [mem_variationalInequalitySet_iff]

/-- A dual-valued operator $A : E \to E^*$ is *monotone on $C$* if
$\langle A(x) - A(y), x - y \rangle \ge 0$ for all $x, y \in C$. -/
@[expose]
def IsDualMonotoneOn [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (C : Set E) (A : E → StrongDual ℝ E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, 0 ≤ (A x - A y) (x - y)

/-- Definitional unfolding of `PaperLib.Optimization.IsDualMonotoneOn`. -/
lemma isDualMonotoneOn_def [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (C : Set E) (A : E → StrongDual ℝ E) :
    IsDualMonotoneOn C A ↔ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ (A x - A y) (x - y) :=
  Iff.rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsDualMonotoneOn`. -/
@[grind =]
lemma isDualMonotoneOn_iff [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {C : Set E} {A : E → StrongDual ℝ E} :
    IsDualMonotoneOn C A ↔ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ (A x - A y) (x - y) :=
  Iff.rfl

/-- On the empty set, every dual-valued operator is vacuously dual monotone. -/
lemma isDualMonotoneOn_empty [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (A : E → StrongDual ℝ E) :
    IsDualMonotoneOn (∅ : Set E) A :=
  fun _ h ↦ False.elim h

/-- The zero dual-valued operator is monotone on any subset `C`. -/
lemma isDualMonotoneOn_zero [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] (C : Set E) :
    IsDualMonotoneOn C (0 : E → StrongDual ℝ E) :=
  fun _ _ _ _ ↦ by simp

/-- Restriction to a subset preserves dual monotonicity. -/
lemma IsDualMonotoneOn.mono [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {C D : Set E} {A : E → StrongDual ℝ E} (hA : IsDualMonotoneOn C A) (hDC : D ⊆ C) :
    IsDualMonotoneOn D A :=
  fun x hx y hy ↦ hA x (hDC hx) y (hDC hy)

end SolutionSets

/-! ### Variational Inequality to Equilibrium Bridge -/

section VIBridge

variable {E : Type*}

/-- The equilibrium bifunction associated with a dual-valued operator $A : E \to E^*$:
$(z, y) \mapsto A(z)(y - z)$. -/
@[expose]
def viBifunction [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (A : E → StrongDual ℝ E) (z y : E) : ℝ :=
  A z (y - z)

/-- Definitional unfolding of `PaperLib.Optimization.viBifunction`. -/
lemma viBifunction_def [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (A : E → StrongDual ℝ E) (z y : E) :
    viBifunction A z y = A z (y - z) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.viBifunction`. -/
@[grind =]
lemma viBifunction_apply [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (A : E → StrongDual ℝ E) (z y : E) :
    viBifunction A z y = A z (y - z) :=
  rfl

/-- Equilibrium solutions of `viBifunction A` on `C` coincide with solutions of the Stampacchia
variational inequality `variationalInequalitySet C A`. -/
@[simp]
theorem equilibriumSet_viBifunction [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (C : Set E) (A : E → StrongDual ℝ E) :
    equilibriumSet C (viBifunction A) = variationalInequalitySet C A :=
  rfl

/-- For a continuous dual-monotone operator $A : C \to E^*$ on a convex set $C$ in a seminormed
real space, `viBifunction A` is an equilibrium bifunction on $C$. -/
theorem isEquilibriumBifunction_viBifunction [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {A : E → StrongDual ℝ E} (hC : Convex ℝ C)
    (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A) :
    IsEquilibriumBifunction C (viBifunction A) := by
  refine IsEquilibriumBifunction.of_continuousOn_left ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp [viBifunction_apply]
  · intro x hx y hy
    have hm := hA_mono x hx y hy
    simp only [viBifunction_apply]
    have hxy : y - x = -(x - y) := by abel
    rw [hxy, map_neg]
    simp only [FunLike.coe_sub, Pi.sub_apply, sub_nonneg] at hm
    linarith
  · intro y _
    exact hA_cont.clm_apply (continuous_const.sub continuous_id).continuousOn
  · intro x _
    refine ⟨hC, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [viBifunction_apply]
    have hsub : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
      have hx_comb : x = a • x + b • x := (Convex.combo_self hab x).symm
      calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a • x + b • x) := by rw [← hx_comb]
        _ = a • (y₁ - x) + b • (y₂ - x) := by rw [smul_sub, smul_sub]; abel
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · intro x _
    exact ((A x).continuous.comp (continuous_id.sub continuous_const)).lowerSemicontinuous
      |>.lowerSemicontinuousOn C

section InnerProduct

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product form of `viBifunction`: composing a primal operator $A : E \to E$ with
`InnerProductSpace.toDualMap ℝ E` turns `viBifunction` into
$(z, y) \mapsto \langle A z, y - z \rangle$. -/
lemma viBifunction_toDualMap (A : E → E) (z y : E) :
    viBifunction (⇑(InnerProductSpace.toDualMap ℝ E) ∘ A) z y = ⟪A z, y - z⟫_ℝ :=
  rfl

/-- Identification of `variationalInequalitySet` via `InnerProductSpace.toDualMap ℝ E` with
`GameTheory.IsVariationalInequalitySol`. -/
lemma mem_variationalInequalitySet_toDualMap_iff {C : Set E} {A : E → E} {x : E} :
    x ∈ variationalInequalitySet C (⇑(InnerProductSpace.toDualMap ℝ E) ∘ A) ↔
      GameTheory.IsVariationalInequalitySol C A x :=
  Iff.rfl

/-- Set-level identification of `variationalInequalitySet` via `InnerProductSpace.toDualMap ℝ E`
with `{x | GameTheory.IsVariationalInequalitySol C A x}`. -/
theorem variationalInequalitySet_toDualMap_eq (C : Set E) (A : E → E) :
    variationalInequalitySet C (⇑(InnerProductSpace.toDualMap ℝ E) ∘ A) =
      {x | GameTheory.IsVariationalInequalitySol C A x} :=
  rfl

/-- Dual monotonicity of `InnerProductSpace.toDualMap ℝ E ∘ A` coincides with
`GameTheory.IsMonotoneOperatorOn C A`. -/
lemma isDualMonotoneOn_toDualMap_iff {C : Set E} {A : E → E} :
    IsDualMonotoneOn C (⇑(InnerProductSpace.toDualMap ℝ E) ∘ A) ↔
      GameTheory.IsMonotoneOperatorOn C A := by
  simp only [IsDualMonotoneOn, GameTheory.isMonotoneOperatorOn_iff, Function.comp_apply,
    sub_apply, InnerProductSpace.toDualMap_apply_apply, inner_sub_left]

/-- Inner-product variational inequality bifunction criterion: if $A : E \to E$ is continuous and
monotone on a convex set $C$, then $(z, y) \mapsto \langle A z, y - z \rangle$ is an equilibrium
bifunction on $C$. -/
theorem isEquilibriumBifunction_viBifunction_of_isMonotoneOperatorOn {C : Set E} {A : E → E}
    (hC : Convex ℝ C) (hA_cont : ContinuousOn A C)
    (hA_mono : GameTheory.IsMonotoneOperatorOn C A) :
    IsEquilibriumBifunction C (fun z y ↦ ⟪A z, y - z⟫_ℝ) := by
  have hcont : ContinuousOn (⇑(InnerProductSpace.toDualMap ℝ E) ∘ A) C :=
    (InnerProductSpace.toDualMap ℝ E).continuous.comp_continuousOn hA_cont
  have hmono : IsDualMonotoneOn C (⇑(InnerProductSpace.toDualMap ℝ E) ∘ A) :=
    isDualMonotoneOn_toDualMap_iff.mpr hA_mono
  exact isEquilibriumBifunction_viBifunction hC hcont hmono

end InnerProduct

section Hilbert

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space form of `viBifunction`: composing a primal operator $A : E \to E$ with
`InnerProductSpace.toDual ℝ E` turns `viBifunction` into
$(z, y) \mapsto \langle A z, y - z \rangle$. -/
lemma viBifunction_comp_toDual (A : E → E) (z y : E) :
    viBifunction (⇑(InnerProductSpace.toDual ℝ E) ∘ A) z y = ⟪A z, y - z⟫_ℝ :=
  rfl

/-- Membership in `variationalInequalitySet` via `InnerProductSpace.toDual ℝ E`. -/
lemma mem_variationalInequalitySet_comp_toDual_iff {C : Set E} {A : E → E} {x : E} :
    x ∈ variationalInequalitySet C (⇑(InnerProductSpace.toDual ℝ E) ∘ A) ↔
      x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪A x, y - x⟫_ℝ :=
  Iff.rfl

/-- Identification of `variationalInequalitySet` via `InnerProductSpace.toDual ℝ E` with
`GameTheory.IsVariationalInequalitySol`. -/
lemma mem_variationalInequalitySet_comp_toDual_iff_isVariationalInequalitySol
    {C : Set E} {A : E → E} {x : E} :
    x ∈ variationalInequalitySet C (⇑(InnerProductSpace.toDual ℝ E) ∘ A) ↔
      GameTheory.IsVariationalInequalitySol C A x :=
  Iff.rfl

/-- Set-level identification of `variationalInequalitySet` via `InnerProductSpace.toDual ℝ E` with
`{x | GameTheory.IsVariationalInequalitySol C A x}`. -/
theorem variationalInequalitySet_comp_toDual_eq (C : Set E) (A : E → E) :
    variationalInequalitySet C (⇑(InnerProductSpace.toDual ℝ E) ∘ A) =
      {x | GameTheory.IsVariationalInequalitySol C A x} :=
  rfl

/-- Dual monotonicity of `InnerProductSpace.toDual ℝ E ∘ A` coincides with inner-product
monotonicity on `C`. -/
lemma isDualMonotoneOn_comp_toDual_iff {C : Set E} {A : E → E} :
    IsDualMonotoneOn C (⇑(InnerProductSpace.toDual ℝ E) ∘ A) ↔
      ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪A x - A y, x - y⟫_ℝ := by
  simp [IsDualMonotoneOn, inner_sub_left]

/-- Dual monotonicity of `InnerProductSpace.toDual ℝ E ∘ A` coincides with
`GameTheory.IsMonotoneOperatorOn C A`. -/
lemma isDualMonotoneOn_comp_toDual_iff_isMonotoneOperatorOn {C : Set E} {A : E → E} :
    IsDualMonotoneOn C (⇑(InnerProductSpace.toDual ℝ E) ∘ A) ↔
      GameTheory.IsMonotoneOperatorOn C A :=
  isDualMonotoneOn_comp_toDual_iff

/-- Hilbert-space variational inequality bifunction criterion: if $A : E \to E$ is continuous and
monotone on a convex set $C$, then $(z, y) \mapsto \langle A z, y - z \rangle$ is an equilibrium
bifunction on $C$. -/
theorem isEquilibriumBifunction_viBifunction_comp_toDual {C : Set E} {A : E → E}
    (hC : Convex ℝ C) (hA_cont : ContinuousOn A C)
    (hA_mono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪A x - A y, x - y⟫_ℝ) :
    IsEquilibriumBifunction C (fun z y ↦ ⟪A z, y - z⟫_ℝ) :=
  isEquilibriumBifunction_viBifunction hC
    ((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hA_cont)
    (isDualMonotoneOn_comp_toDual_iff.mpr hA_mono)

end Hilbert

end VIBridge

/-! ### Minty's Lemma, Closedness, and Convexity -/

section Minty

variable {E : Type*}

/-- **Minty's lemma**: for an equilibrium bifunction $f$ on a convex set $C$ and any $x \in C$,
$x$ is an equilibrium point ($\forall y \in C,\, 0 \le f(x, y)$) if and only if
$f(y, x) \le 0$ for all $y \in C$. -/
theorem mem_equilibriumSet_iff_forall_le_zero [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → E → ℝ} (hC : Convex ℝ C) (hf : IsEquilibriumBifunction C f)
    {x : E} (hx : x ∈ C) :
    (∀ y ∈ C, 0 ≤ f x y) ↔ (∀ y ∈ C, f y x ≤ 0) := by
  constructor
  · intro h y hy
    have hmono := hf.mono_add_le hx hy
    linarith [h y hy]
  · intro h y hy
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • y + (1 - t) • x) y ≤ f x y + ε :=
      hf.eventually_le_of_pos hx hy hy hε
    obtain ⟨t, ht_le, ht_pos_lt⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hxt_mem : t • y + (1 - t) • x ∈ C :=
      hC hy hx ht_pos_lt.1.le (sub_nonneg.mpr ht_pos_lt.2.le) (add_sub_cancel t 1)
    have hconv := (hf.convexOn hxt_mem).2 hy hx ht_pos_lt.1.le
      (sub_nonneg.mpr ht_pos_lt.2.le) (add_sub_cancel t 1)
    rw [hf.self_eq_zero hxt_mem] at hconv
    have hnonpos : (1 - t) * f (t • y + (1 - t) • x) x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_pos_lt.2.le) (h _ hxt_mem)
    have hmul : 0 ≤ t * f (t • y + (1 - t) • x) y := by
      simp only [smul_eq_mul] at hconv
      linarith
    have hft : 0 ≤ f (t • y + (1 - t) • x) y :=
      nonneg_of_mul_nonneg_right hmul ht_pos_lt.1
    exact hft.trans ht_le

/-- Minty intersection representation of the equilibrium solution set:
$\mathrm{EP}(C, f) = C \cap \bigcap_{y \in C} \{x \in C \mid f(y, x) \le 0\}$. -/
theorem equilibriumSet_eq_iInter_minty [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) :
    equilibriumSet C f = C ∩ ⋂ y ∈ C, {x ∈ C | f y x ≤ 0} := by
  ext x
  simp only [mem_equilibriumSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy ↦ ⟨hx, (mem_equilibriumSet_iff_forall_le_zero hf.convex hf hx).mp h y hy⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, (mem_equilibriumSet_iff_forall_le_zero hf.convex hf hx).mpr fun y hy ↦ (h y hy).2⟩

private lemma isClosed_inter_le_of_lowerSemicontinuousOn [TopologicalSpace E] {C : Set E}
    {g : E → ℝ} (hC : IsClosed C) (hg : LowerSemicontinuousOn g C) :
    IsClosed {x ∈ C | g x ≤ 0} := by
  obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hg 0
  have heq : {x ∈ C | g x ≤ 0} = C ∩ g ⁻¹' Set.Iic 0 := rfl
  rw [heq, hv_eq]
  exact hC.inter hv_closed

/-- The equilibrium solution set of an equilibrium bifunction on a closed set $C$ is closed. -/
theorem isClosed_equilibriumSet [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → E → ℝ} (hC : IsClosed C) (hf : IsEquilibriumBifunction C f) :
    IsClosed (equilibriumSet C f) := by
  rw [equilibriumSet_eq_iInter_minty hf]
  exact hC.inter <| isClosed_biInter fun y hy ↦
    isClosed_inter_le_of_lowerSemicontinuousOn hC (hf.lowerSemicontinuousOn hy)

/-- The equilibrium solution set of an equilibrium bifunction is convex. -/
theorem convex_equilibriumSet [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) :
    Convex ℝ (equilibriumSet C f) := by
  rw [equilibriumSet_eq_iInter_minty hf]
  exact hf.convex.inter <| convex_iInter fun y ↦ convex_iInter fun hy ↦
    (hf.convexOn hy).convex_le 0

/-- For a continuous dual-valued operator on a closed set $C$ in a seminormed real space, the
variational inequality solution set `variationalInequalitySet C A` is closed. -/
theorem isClosed_variationalInequalitySet [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {A : E → StrongDual ℝ E} (hC : IsClosed C) (hA : ContinuousOn A C) :
    IsClosed (variationalInequalitySet C A) := by
  have heq : variationalInequalitySet C A = C ∩ ⋂ y ∈ C, {x ∈ C | 0 ≤ A x (y - x)} := by
    ext x
    simp only [mem_variationalInequalitySet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ ⟨hx, h y hy⟩⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ (h y hy).2⟩⟩
  rw [heq]
  refine hC.inter <| isClosed_biInter fun y _ ↦ ?_
  have hcont : ContinuousOn (fun x ↦ A x (y - x)) C :=
    hA.clm_apply (continuous_const.sub continuous_id).continuousOn
  exact hcont.preimage_isClosed_of_isClosed hC isClosed_Ici

/-- For a continuous dual-monotone operator on a convex set $C$ in a seminormed real space, the
variational inequality solution set `variationalInequalitySet C A` is convex. -/
theorem convex_variationalInequalitySet [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {A : E → StrongDual ℝ E} (hC : Convex ℝ C)
    (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A) :
    Convex ℝ (variationalInequalitySet C A) := by
  rw [← equilibriumSet_viBifunction]
  exact convex_equilibriumSet (isEquilibriumBifunction_viBifunction hC hA_cont hA_mono)

/-- **Minty's lemma for Stampacchia variational inequalities**: for a continuous dual-monotone
operator `A` on a convex set `C`, a point `x ∈ C` solves `VI(C, A)` if and only if
`0 ≤ A y (y - x)` for all `y ∈ C`. -/
theorem mem_variationalInequalitySet_iff_minty [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {A : E → StrongDual ℝ E} (hC : Convex ℝ C)
    (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A) {x : E} (hx : x ∈ C) :
    (∀ y ∈ C, 0 ≤ A x (y - x)) ↔ (∀ y ∈ C, 0 ≤ A y (y - x)) := by
  have heq := mem_equilibriumSet_iff_forall_le_zero hC
    (isEquilibriumBifunction_viBifunction hC hA_cont hA_mono) hx
  simp only [viBifunction_apply] at heq
  refine heq.trans (forall₂_congr fun y _ ↦ ?_)
  rw [show x - y = -(y - x) by abel, map_neg, neg_nonpos]

end Minty

/-! ### Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on $C = [0, \infty) \subseteq \mathbb{R}$, the bifunction
$f(x, y) = x (y - x)$ is an equilibrium bifunction. -/
theorem isEquilibriumBifunction_Ici_mul_sub :
    IsEquilibriumBifunction (Set.Ici (0 : ℝ)) (fun x y : ℝ ↦ x * (y - x)) := by
  refine IsEquilibriumBifunction.of_continuousOn_left ?_ ?_ ?_ ?_ ?_
  · intro x _; simp
  · intro x _ y _
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    linarith
  · intro y _
    exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  · intro x _
    refine ⟨convex_Ici 0, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [smul_eq_mul]
    have hx : x = (a + b) * x := by rw [hab, one_mul]
    calc x * (a * y₁ + b * y₂ - x) = x * (a * y₁ + b * y₂ - (a + b) * x) := by rw [← hx]
      _ = a * (x * (y₁ - x)) + b * (x * (y₂ - x)) := by ring
  · intro x _
    exact (continuous_const.mul (continuous_id.sub continuous_const)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _

/-- On $C = [0, \infty) \subseteq \mathbb{R}$, the equilibrium solution set of
$f(x, y) = x (y - x)$ is the singleton $\{0\}$. -/
theorem equilibriumSet_Ici_mul_sub :
    equilibriumSet (Set.Ici (0 : ℝ)) (fun x y : ℝ ↦ x * (y - x)) = {0} := by
  ext x
  simp only [mem_equilibriumSet_iff, mem_Ici, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    have h0 := h 0 le_rfl
    nlinarith
  · rintro rfl
    exact ⟨le_rfl, fun y _ ↦ by simp⟩

/-- Sharpness witness for convexity of `variationalInequalitySet`: on the non-convex set
$C = \{-1, 1\} \subseteq \mathbb{R}$ with $A = 0$, the solution set is $\{-1, 1\}$, which is not
convex. -/
theorem variationalInequalitySet_pair_zero_not_convex :
    variationalInequalitySet ({-1, 1} : Set ℝ) (0 : ℝ → StrongDual ℝ ℝ) = {-1, 1} ∧
      ¬ Convex ℝ (variationalInequalitySet ({-1, 1} : Set ℝ) (0 : ℝ → StrongDual ℝ ℝ)) := by
  rw [variationalInequalitySet_zero]
  refine ⟨rfl, fun hconv ↦ ?_⟩
  have hmem : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈ ({-1, 1} : Set ℝ) :=
    hconv (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmem

/-- Sharpness witness for Minty's equivalence under non-convexity: on $C = \{-1, 1\} \subseteq
\mathbb{R}$ with the smooth monotone operator $A(x)(v) = x \cdot v$, `IsDualMonotoneOn C A` and
`ContinuousOn A C` hold, `variationalInequalitySet C A = ∅`, yet $1 \in C$ satisfies the Minty
inequality $\mathrm{viBifunction}\,A\,y\,1 \le 0$ for all $y \in C$. -/
theorem exists_minty_notMem_variationalInequalitySet_nonconvex :
    let C : Set ℝ := {-1, 1}
    let A : ℝ → StrongDual ℝ ℝ := fun x ↦ x • ContinuousLinearMap.id ℝ ℝ
    IsDualMonotoneOn C A ∧ ContinuousOn A C ∧ variationalInequalitySet C A = ∅ ∧
      ((1 : ℝ) ∈ C ∧ ∀ y ∈ C, viBifunction A y 1 ≤ 0) := by
  intro C A
  refine ⟨fun x _ y _ ↦ ?_, ?_, ?_, by simp [C], ?_⟩
  · simp only [A, FunLike.coe_sub, Pi.sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x - y)]
  · exact (continuous_id.smul continuous_const).continuousOn
  · ext x
    simp only [variationalInequalitySet_def, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_and, not_forall, not_le, C, A, mem_insert_iff, mem_singleton_iff,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rintro (rfl | rfl)
    · exact ⟨1, Or.inr rfl, by norm_num⟩
    · exact ⟨-1, Or.inl rfl, by norm_num⟩
  · intro y hy
    rcases hy with rfl | rfl <;>
      simp [viBifunction_apply, A, ContinuousLinearMap.id_apply]

/-- Sharpness witness for `(A3)` in Minty's lemma: on $C = [0, 1] \subseteq \mathbb{R}$, the
bifunction $f(x, y) = (\mathbf{1}_{x \le 0} \cdot (-1)) (y - x)$ satisfies `(A1)`, `(A2)`, and
`(A4)`, fails `(A3)`, and admits a Minty point $0 \in C$ ($\forall y \in C,\, f(y, 0) \le 0$)
that is not an equilibrium point ($0 \notin \mathrm{EP}(C, f)$). -/
theorem exists_minty_notMem_equilibriumSet_without_limsup_le :
    ∃ (C : Set ℝ) (f : ℝ → ℝ → ℝ),
      Convex ℝ C ∧
      (∀ x ∈ C, f x x = 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, f x y + f y x ≤ 0) ∧
      (∀ x ∈ C, ConvexOn ℝ C (f x)) ∧
      (∀ x ∈ C, LowerSemicontinuousOn (f x) C) ∧
      ¬ IsEquilibriumBifunction C f ∧
      (∃ x ∈ C, (∀ y ∈ C, f y x ≤ 0) ∧ x ∉ equilibriumSet C f) := by
  let c : ℝ → ℝ := fun x ↦ if x ≤ 0 then -1 else 0
  let f : ℝ → ℝ → ℝ := fun x y ↦ c x * (y - x)
  refine ⟨Set.Icc 0 1, f, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_, 0, ?_, ?_, ?_⟩
  · intro x _; simp [f]
  · intro x _ y _
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;> simp [f, c, hx, hy] <;> nlinarith
  · intro x _
    refine ⟨convex_Icc 0 1, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [f, smul_eq_mul]
    have hx : x = (a + b) * x := by rw [hab, one_mul]
    calc c x * (a * y₁ + b * y₂ - x) = c x * (a * y₁ + b * y₂ - (a + b) * x) := by rw [← hx]
      _ = a * (c x * (y₁ - x)) + b * (c x * (y₂ - x)) := by ring
  · intro x _
    exact (continuous_const.mul (continuous_id.sub continuous_const)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  · intro hf
    have hlim := hf.limsup_le (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hcongr : (fun t : ℝ ↦ (f (t • (1 : ℝ) + (1 - t) • (0 : ℝ)) 1 : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ (0 : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_gt : ¬ t ≤ 0 := not_le.mpr ht
      simp [f, c, ht_gt]
    rw [Filter.limsup_congr hcongr] at hlim
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    rw [Filter.limsup_const] at hlim
    have hf01 : f 0 1 = -1 := by simp [f, c]
    rw [hf01] at hlim
    exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 : ℝ) < 0)) hlim
  · exact Set.left_mem_Icc.mpr zero_le_one
  · intro y hy
    by_cases hy0 : y ≤ 0
    · have : y = 0 := le_antisymm hy0 hy.1
      subst this; simp [f]
    · simp [f, c, hy0]
  · simp only [mem_equilibriumSet_iff, not_and, not_forall, not_le]
    intro _
    exact ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp [f, c]⟩

private lemma limsup_segment_le_of_continuous {f : ℝ → ℝ → ℝ}
    (hf : ∀ y, Continuous (fun x ↦ f x y)) (x y z : ℝ) :
    Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≤
      (f x y : EReal) := by
  let γ : ℝ → ℝ := fun t ↦ t • z + (1 - t) • x
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hγ_zero : γ 0 = x := by simp [γ]
  have hcomp : Continuous (fun t : ℝ ↦ f (γ t) y) := (hf y).comp hγ_cont
  have h0 : Tendsto (fun t : ℝ ↦ f (γ t) y) (𝓝 (0 : ℝ)) (𝓝 (f x y)) := by
    simpa [hγ_zero] using hcomp.tendsto 0
  have hlim : Tendsto (fun t : ℝ ↦ (f (γ t) y : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (f x y : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp (h0.mono_left nhdsWithin_le_nhds)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  exact hlim.limsup_eq.le

/-- Sharpness witness for `(A2)` in Minty's lemma: on $C = [0, 1] \subseteq \mathbb{R}$, the
bifunction $f(x, y) = -x (y - x)$ satisfies `(A1)`, `(A3)`, and `(A4)`, fails `(A2)`, and
admits an equilibrium point $0 \in \mathrm{EP}(C, f)$ failing the Minty condition
$f(1, 0) \le 0$. -/
theorem exists_equilibriumSet_not_minty_without_mono_add_le :
    ∃ (C : Set ℝ) (f : ℝ → ℝ → ℝ),
      Convex ℝ C ∧
      (∀ x ∈ C, f x x = 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≤
          (f x y : EReal)) ∧
      (∀ x ∈ C, ConvexOn ℝ C (f x)) ∧
      (∀ x ∈ C, LowerSemicontinuousOn (f x) C) ∧
      ¬ IsEquilibriumBifunction C f ∧
      (∃ x ∈ equilibriumSet C f, ¬ ∀ y ∈ C, f y x ≤ 0) := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ -x * (y - x)
  refine ⟨Set.Icc 0 1, f, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_, 0, ?_, ?_⟩
  · intro x _; simp [f]
  · intro x _ y _ z _
    exact limsup_segment_le_of_continuous
      (fun y ↦ continuous_id.neg.mul (continuous_const.sub continuous_id)) x y z
  · intro x _
    refine ⟨convex_Icc 0 1, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [f, smul_eq_mul]
    have hx : x = (a + b) * x := by rw [hab, one_mul]
    calc -x * (a * y₁ + b * y₂ - x) = -x * (a * y₁ + b * y₂ - (a + b) * x) := by rw [← hx]
      _ = a * (-x * (y₁ - x)) + b * (-x * (y₂ - x)) := by ring
  · intro x _
    exact (continuous_const.mul (continuous_id.sub continuous_const)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  · intro hf
    have h := hf.mono_add_le (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    norm_num [f] at h
  · simp [mem_equilibriumSet_iff, f]
  · push Not
    exact ⟨1, Set.right_mem_Icc.mpr zero_le_one, by norm_num [f]⟩

/-- Sharpness witness for convexity in `(A4)`: on $C = [-1, 1] \subseteq \mathbb{R}$, the
bifunction $f(x, y) = x (y - x) - (y - x)^2$ satisfies `(A1)`, `(A2)`, `(A3)`, and lower
semicontinuity in `(A4)`, fails convexity in `(A4)`, and admits a Minty point $0 \in C$
($\forall y \in C,\, f(y, 0) \le 0$) that is not an equilibrium point
($0 \notin \mathrm{EP}(C, f)$). -/
theorem exists_minty_notMem_equilibriumSet_without_convexOn :
    ∃ (C : Set ℝ) (f : ℝ → ℝ → ℝ),
      Convex ℝ C ∧
      (∀ x ∈ C, f x x = 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, f x y + f y x ≤ 0) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
        Filter.limsup (fun t : ℝ ↦ (f (t • z + (1 - t) • x) y : EReal)) (𝓝[>] 0) ≤
          (f x y : EReal)) ∧
      (∀ x ∈ C, LowerSemicontinuousOn (f x) C) ∧
      ¬ IsEquilibriumBifunction C f ∧
      (∃ x ∈ C, (∀ y ∈ C, f y x ≤ 0) ∧ x ∉ equilibriumSet C f) := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ x * (y - x) - (y - x) ^ 2
  refine ⟨Set.Icc (-1) 1, f, convex_Icc (-1) 1, ?_, ?_, ?_, ?_, ?_, 0, ?_, ?_, ?_⟩
  · intro x _; simp [f]
  · intro x _ y _
    have hsq : 0 ≤ 3 * (x - y) ^ 2 := by positivity
    dsimp only [f]
    linarith
  · intro x _ y _ z _
    exact limsup_segment_le_of_continuous (fun y ↦
      (continuous_id.mul (continuous_const.sub continuous_id)).sub
        ((continuous_const.sub continuous_id).pow 2)) x y z
  · intro x _
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).sub
      ((continuous_id.sub continuous_const).pow 2)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  · intro hf
    have hconv := (hf.convexOn (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)).2
      (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [f] at hconv
  · constructor <;> norm_num
  · intro y _
    have hsq : 0 ≤ 2 * y ^ 2 := by positivity
    dsimp only [f]
    linarith
  · simp only [mem_equilibriumSet_iff, not_and, not_forall, not_le]
    intro _
    exact ⟨1, Set.right_mem_Icc.mpr (by norm_num), by norm_num [f]⟩

end Witnesses

end PaperLib.Optimization
