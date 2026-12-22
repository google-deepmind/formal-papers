module

public import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering
public import PaperLib.Topology.FixedPoint.MultivaluedWellPosed
public import PaperLib.Topology.MetricSpace.TakahashiConvex

/-!
# Strict Fixed Points, Admissible Perturbations, and Multivalued Ćirić–Picard Operators

This module develops reusable theory for set-valued iterates (`Function.setValuedIter`),
Rus–Berinde admissible operator perturbations (`Function.IsAdmissiblePerturbMap`,
`Function.admissiblePerturb`) together with Takahashi convex perturbations and fixed-point /
strict fixed-point (`Function.IsStrictMultivaluedFixedPt`, `Function.strictMultivaluedFixedPoints`)
invariance, extended Hausdorff singleton/union estimates, general Cauchy–Toeplitz convolution decay,
multivalued Picard and strong retraction-displacement (`Ψ`-MP) operators, quasi-contractions, and
Ćirić-type multivalued fixed-point and retraction-displacement principles.

## Main declarations

- `Function.setValuedIter`, `Function.IsStrictMultivaluedFixedPt.setValuedIter_eq_singleton`:
  set-valued Picard iterates and strict fixed-point iterate invariance.
- `Function.IsAdmissiblePerturbMap`, `Function.admissiblePerturb`,
  `Function.IsAdmissiblePerturbMap.multivaluedFixedPoints_eq`,
  `Function.IsAdmissiblePerturbMap.strictMultivaluedFixedPoints_eq`,
  `Metric.TakahashiConvexStructure.isAdmissiblePerturbMap`,
  `Convex.isAdmissiblePerturbMap_affine`: admissible perturbations and fixed-point invariance.
- `Metric.hausdorffEDist_singleton_right_eq_iSup`,
  `Metric.hausdorffEDist_singleton_right_le_iff`,
  `Metric.edist_le_of_infEDist_add_hausdorffEDist_singleton`,
  `Metric.hausdorffEDist_iUnion_singleton_right_mono`,
  `Metric.hausdorffEDist_iUnion_singleton_right_le`,
  `Metric.tendsto_sum_range_mul_zero_of_summable`:
  extended Hausdorff singleton/union estimates and Cauchy–Toeplitz convolution decay.
- `Metric.IsMultivaluedPicard`, `Metric.IsPsiMultivaluedPicard`,
  `Metric.IsMultivaluedQuasiContraction`, `Metric.IsWeakMultivaluedQuasiContraction`,
  `Metric.IsMultivaluedCiricWith`: Picard, strong retraction-displacement, quasi-contraction,
  and multivalued Ćirić contraction predicates.
- `Metric.IsMultivaluedCiricWith.hausdorffEDist_singleton_le`,
  `Metric.IsMultivaluedCiricWith.strictMultivaluedFixedPoints_eq_singleton`,
  `Metric.IsMultivaluedCiricWith.tendsto_setValuedIter`,
  `Metric.IsMultivaluedCiricWith.retraction_displacement`,
  `Metric.IsMultivaluedCiricWith.isPsiMultivaluedPicard`: Ćirić fixed-point, iteration, and
  retraction-displacement theorems, plus positive and negative witnesses on $\mathbb{R}$.

## References

* Cristina Gheorghe, *Admissible perturbations of a multivalued Picard operator: Ćirić
  contraction condition; fixed point and stability results*, arXiv:2510.26896 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal Topology unitInterval

/-! ### Set-Valued Iterates -/

namespace Function

section SetValuedIterates

variable {X : Type*}

/-- Recursive set-valued iterates $(T^n)_{n \ge 0}$: $T^0(x) = \{x\}$ and
$T^{n+1}(x) = \bigcup_{y \in T^n(x)} T(y)$. -/
def setValuedIter (T : X → Set X) : ℕ → X → Set X
  | 0, x => {x}
  | n + 1, x => ⋃ y ∈ setValuedIter T n x, T y

/-- The zeroth set-valued iterate is the singleton $\{x\}$. -/
@[simp, grind =]
lemma setValuedIter_zero (T : X → Set X) (x : X) : setValuedIter T 0 x = {x} := rfl

/-- Successor recurrence for set-valued iterates:
$T^{n+1}(x) = \bigcup_{y \in T^n(x)} T(y)$. -/
lemma setValuedIter_succ (T : X → Set X) (n : ℕ) (x : X) :
    setValuedIter T (n + 1) x = ⋃ y ∈ setValuedIter T n x, T y := rfl

/-- The first set-valued iterate agrees with $T(x)$. -/
@[simp, grind =]
lemma setValuedIter_one (T : X → Set X) (x : X) : setValuedIter T 1 x = T x := by
  simp [setValuedIter]

/-- Membership characterization for `Function.setValuedIter` at step $n + 1$. -/
@[simp]
lemma mem_setValuedIter_succ_iff {T : X → Set X} {n : ℕ} {x z : X} :
    z ∈ setValuedIter T (n + 1) x ↔ ∃ y ∈ setValuedIter T n x, z ∈ T y := by
  simp [setValuedIter]

/-- Set-valued iterates of a nonempty-valued operator are nonempty at every step. -/
theorem setValuedIter_nonempty {T : X → Set X} (hT : ∀ y, (T y).Nonempty) (n : ℕ) (x : X) :
    (setValuedIter T n x).Nonempty := by
  induction n with
  | zero => exact Set.singleton_nonempty x
  | succ k ih =>
    rcases ih with ⟨y, hy⟩
    rcases hT y with ⟨z, hz⟩
    exact ⟨z, mem_setValuedIter_succ_iff.mpr ⟨y, hy, hz⟩⟩

/-- Set-valued iterates of a singleton correspondence $y \mapsto \{f(y)\}$ recover the ordinary
iterates $\{f^{[n]}(x)\}$. -/
theorem setValuedIter_singleton (f : X → X) (n : ℕ) (x : X) :
    setValuedIter (fun y ↦ {f y}) n x = {f^[n] x} := by
  induction n with
  | zero => simp
  | succ k ih =>
    ext z
    simp [mem_setValuedIter_succ_iff, ih, Function.iterate_succ_apply']

/-- Every set-valued iterate at a strict fixed point $x^*$ remains $\{x^*\}$. -/
theorem IsStrictMultivaluedFixedPt.setValuedIter_eq_singleton {T : X → Set X} {x : X}
    (hx : IsStrictMultivaluedFixedPt T x) (n : ℕ) : setValuedIter T n x = {x} := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [setValuedIter_succ, ih]
    simp [Function.isStrictMultivaluedFixedPt_iff.mp hx]

end SetValuedIterates

/-! ### Admissible Perturbations of Set-Valued Mappings -/

section AdmissiblePerturb

variable {X : Type*}

/-- A map $G : X \times X \to X$ is an *admissible perturbation map* (in the sense of Rus) if
$G(x, x) = x$ for all $x \in X$ and $G(x, y) = x \implies y = x$ for all $x, y \in X$. -/
def IsAdmissiblePerturbMap (G : X → X → X) : Prop :=
  (∀ x, G x x = x) ∧ (∀ x y, G x y = x → y = x)

/-- Definitional unfolding of `Function.IsAdmissiblePerturbMap`. -/
lemma isAdmissiblePerturbMap_def (G : X → X → X) :
    IsAdmissiblePerturbMap G = ((∀ x, G x x = x) ∧ (∀ x y, G x y = x → y = x)) := rfl

/-- Characterization of `Function.IsAdmissiblePerturbMap`. -/
lemma isAdmissiblePerturbMap_iff {G : X → X → X} :
    IsAdmissiblePerturbMap G ↔ (∀ x, G x x = x) ∧ (∀ x y, G x y = x → y = x) := Iff.rfl

/-- Diagonal idempotence $G(x, x) = x$ of an admissible perturbation map. -/
lemma IsAdmissiblePerturbMap.self {G : X → X → X} (hG : IsAdmissiblePerturbMap G) (x : X) :
    G x x = x := hG.1 x

/-- Left fixed cancellation $G(x, y) = x \implies y = x$ of an admissible perturbation map. -/
lemma IsAdmissiblePerturbMap.eq_of_eq_left {G : X → X → X} (hG : IsAdmissiblePerturbMap G)
    {x y : X} (h : G x y = x) : y = x := hG.2 x y h

/-- The $G$-perturbation $T_G(x) = \{G(x, u) \mid u \in T(x)\}$ of a set-valued map
$T : X \to \mathcal{P}(X)$. -/
def admissiblePerturb (G : X → X → X) (T : X → Set X) (x : X) : Set X := G x '' T x

/-- Definitional unfolding of `Function.admissiblePerturb`. -/
lemma admissiblePerturb_def (G : X → X → X) (T : X → Set X) (x : X) :
    admissiblePerturb G T x = G x '' T x := rfl

/-- Membership characterization for `Function.admissiblePerturb`. -/
@[simp]
lemma mem_admissiblePerturb_iff {G : X → X → X} {T : X → Set X} {x z : X} :
    z ∈ admissiblePerturb G T x ↔ ∃ u ∈ T x, G x u = z := Iff.rfl

/-- An admissible perturbation preserves pointwise nonemptiness. -/
lemma admissiblePerturb_nonempty (G : X → X → X) {T : X → Set X} (hT : ∀ x, (T x).Nonempty)
    (x : X) : (admissiblePerturb G T x).Nonempty := (hT x).image (G x)

/-- Perturbing a singleton map yields the singleton $\{G(x, f(x))\}$. -/
@[simp]
lemma admissiblePerturb_singleton (G : X → X → X) (f : X → X) (x : X) :
    admissiblePerturb G (fun y ↦ {f y}) x = {G x (f x)} := by
  simp [admissiblePerturb]

/-- Fixed-point invariance under admissible perturbations:
$x \in T_G(x) \iff x \in T(x)$. -/
theorem IsAdmissiblePerturbMap.isMultivaluedFixedPt_iff {G : X → X → X}
    (hG : IsAdmissiblePerturbMap G) (T : X → Set X) (x : X) :
    IsMultivaluedFixedPt (admissiblePerturb G T) x ↔ IsMultivaluedFixedPt T x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hGu⟩
    rw [Function.isMultivaluedFixedPt_iff]
    rwa [hG.eq_of_eq_left hGu] at hu
  · intro hx
    exact ⟨x, hx, hG.self x⟩

/-- Fixed-point set equality under admissible perturbations:
$\mathrm{Fix}(T_G) = \mathrm{Fix}(T)$. -/
theorem IsAdmissiblePerturbMap.multivaluedFixedPoints_eq {G : X → X → X}
    (hG : IsAdmissiblePerturbMap G) (T : X → Set X) :
    multivaluedFixedPoints (admissiblePerturb G T) = multivaluedFixedPoints T :=
  Set.ext fun x ↦ hG.isMultivaluedFixedPt_iff T x

/-- Strict fixed-point invariance under admissible perturbations:
$T_G(x) = \{x\} \iff T(x) = \{x\}$. -/
theorem IsAdmissiblePerturbMap.isStrictMultivaluedFixedPt_iff {G : X → X → X}
    (hG : IsAdmissiblePerturbMap G) (T : X → Set X) (x : X) :
    IsStrictMultivaluedFixedPt (admissiblePerturb G T) x ↔ IsStrictMultivaluedFixedPt T x := by
  refine ⟨fun hTG ↦ ?_, fun hT ↦ ?_⟩
  · have hTG' : admissiblePerturb G T x = {x} := Function.isStrictMultivaluedFixedPt_iff.mp hTG
    have hmem : x ∈ admissiblePerturb G T x := by rw [hTG']; exact Set.mem_singleton x
    rcases hmem with ⟨u₀, hu₀, hGu₀⟩
    have hx_mem : x ∈ T x := by rwa [hG.eq_of_eq_left hGu₀] at hu₀
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy.symm ▸ hx_mem⟩
    have hGy : G x y ∈ admissiblePerturb G T x := ⟨y, hy, rfl⟩
    rw [hTG', Set.mem_singleton_iff] at hGy
    exact hG.eq_of_eq_left hGy
  · rw [Function.isStrictMultivaluedFixedPt_iff, admissiblePerturb_def,
      Function.isStrictMultivaluedFixedPt_iff.mp hT, Set.image_singleton, hG.self]

/-- Strict fixed-point set equality under admissible perturbations:
$\mathrm{SFix}(T_G) = \mathrm{SFix}(T)$. -/
theorem IsAdmissiblePerturbMap.strictMultivaluedFixedPoints_eq {G : X → X → X}
    (hG : IsAdmissiblePerturbMap G) (T : X → Set X) :
    strictMultivaluedFixedPoints (admissiblePerturb G T) = strictMultivaluedFixedPoints T :=
  Set.ext fun x ↦ hG.isStrictMultivaluedFixedPt_iff T x

end AdmissiblePerturb

end Function

/-! ### Takahashi Convex and Affine Admissible Perturbation Bridges -/

section TakahashiAffineBridges

/-- Any Takahashi convex structure $W$ on a metric space $X$ with parameter $\lambda \in [0, 1)$
defines an admissible perturbation map $(x, y) \mapsto W(x, y; \lambda)$. -/
theorem Metric.TakahashiConvexStructure.isAdmissiblePerturbMap {X : Type*} [MetricSpace X]
    (W : Metric.TakahashiConvexStructure X) {t : unitInterval} (ht : (t : ℝ) < 1) :
    Function.IsAdmissiblePerturbMap (fun x y ↦ W.combo x y t) := by
  refine ⟨fun x ↦ W.combo_self x t, fun x y hxy ↦ ?_⟩
  have hdist : dist x (W.combo x y t) = 0 := by dsimp only at hxy; rw [hxy, dist_self]
  rw [W.dist_left_combo_eq] at hdist
  exact (dist_eq_zero.mp ((mul_eq_zero.mp hdist).resolve_left (sub_ne_zero.mpr (ne_of_gt ht)))).symm

/-- On any convex subset $C$ of a real vector space with parameter $\lambda \in [0, 1)$, the
affine combination $(x, y) \mapsto \lambda x + (1 - \lambda) y$ defines an admissible perturbation
map on $C$. -/
theorem Convex.isAdmissiblePerturbMap_affine {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : Set V} (hC : Convex ℝ C) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Function.IsAdmissiblePerturbMap (fun x y : C ↦
      (⟨lam • (x : V) + (1 - lam) • (y : V),
        hC x.property y.property hlam0 (sub_nonneg.mpr hlam1.le) (add_sub_cancel lam 1)⟩ : C)) := by
  refine ⟨fun x ↦ Subtype.ext ?_, fun x y hxy ↦ Subtype.ext ?_⟩
  · dsimp only
    rw [← add_smul, add_sub_cancel, one_smul]
  · have hval : lam • (x : V) + (1 - lam) • (y : V) = (x : V) := congrArg Subtype.val hxy
    have hx_split : (x : V) = lam • (x : V) + (1 - lam) • (x : V) := by
      rw [← add_smul, add_sub_cancel, one_smul]
    have hdiff : (1 - lam) • ((y : V) - (x : V)) = 0 := by
      rw [smul_sub]
      nth_rw 2 [hx_split] at hval
      exact sub_eq_zero.mpr (add_left_cancel hval)
    have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left h1lam)

end TakahashiAffineBridges

/-! ### Set-to-Set Gap, Extended Hausdorff Estimates, and Cauchy–Toeplitz Decay -/

namespace Metric

section SetGapAndHausdorff

/-- Exact supremum formula for the extended Hausdorff distance to a singleton $\{x\}$: for
nonempty $A$, $\widehat{d}_{\mathrm{H}}(A, \{x\}) = \sup_{y \in A} \widehat{d}(y, x)$. -/
theorem hausdorffEDist_singleton_right_eq_iSup {X : Type*} [PseudoEMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (x : X) :
    hausdorffEDist A {x} = ⨆ y ∈ A, edist y x := by
  rw [hausdorffEDist_def, iSup_singleton]
  simp only [infEDist_singleton]
  refine sup_eq_left.mpr ?_
  rcases hA with ⟨y₀, hy₀⟩
  have h1 : (⨆ z ∈ A, edist z x) ≤ ⨆ z ∈ A, edist z x := le_rfl
  have hle : edist y₀ x ≤ ⨆ z ∈ A, edist z x :=
    iSup_le_iff.mp (iSup_le_iff.mp h1 y₀) hy₀
  exact (infEDist_le_edist_of_mem hy₀).trans (edist_comm x y₀ ▸ hle)

/-- Pointwise bound for the extended Hausdorff distance to a singleton $\{x\}$: for nonempty $A$,
$\widehat{d}_{\mathrm{H}}(A, \{x\}) \le r \iff \forall y \in A,\; \widehat{d}(y, x) \le r$. -/
theorem hausdorffEDist_singleton_right_le_iff {X : Type*} [PseudoEMetricSpace X] {A : Set X}
    (hA : A.Nonempty) {x : X} {r : ℝ≥0∞} :
    hausdorffEDist A {x} ≤ r ↔ ∀ y ∈ A, edist y x ≤ r := by
  rw [hausdorffEDist_def, sup_le_iff, iSup_singleton]
  simp only [iSup_le_iff, infEDist_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases hA with ⟨y₀, hy₀⟩
  exact (infEDist_le_edist_of_mem hy₀).trans (edist_comm x y₀ ▸ h y₀ hy₀)

/-- Triangle inequality for point-to-set distance combined with singleton Hausdorff distance:
$\widehat{d}(y, x^*) \le \widehat{D}(y, A) + \widehat{d}_{\mathrm{H}}(A, \{x^*\})$. -/
theorem edist_le_of_infEDist_add_hausdorffEDist_singleton {X : Type*} [PseudoEMetricSpace X]
    (A : Set X) (y xStar : X) :
    edist y xStar ≤ infEDist y A + hausdorffEDist A {xStar} := by
  simpa only [infEDist_singleton] using
    infEDist_le_infEDist_add_hausdorffEDist (x := y) (s := A) (t := {xStar})

/-- Union scaling lemma comparing two set-valued maps against a target singleton $\{x^*\}$:
if $\widehat{d}_{\mathrm{H}}(T(y), \{x^*\}) \le c \cdot \widehat{d}_{\mathrm{H}}(S(y), \{x^*\})$
for all $y \in Y$, then the same inequality holds on $\bigcup_{y \in Y} T(y)$ and
$\bigcup_{y \in Y} S(y)$. -/
theorem hausdorffEDist_iUnion_singleton_right_mono {X : Type*} [PseudoEMetricSpace X]
    {Y : Set X} (hY : Y.Nonempty) {T S : X → Set X}
    (hT : ∀ y ∈ Y, (T y).Nonempty) (hS : ∀ y ∈ Y, (S y).Nonempty) {xStar : X} {c : ℝ≥0∞}
    (hc : ∀ y ∈ Y, hausdorffEDist (T y) {xStar} ≤ c * hausdorffEDist (S y) {xStar}) :
    hausdorffEDist (⋃ y ∈ Y, T y) {xStar} ≤ c * hausdorffEDist (⋃ y ∈ Y, S y) {xStar} := by
  rcases hY with ⟨y₀, hy₀⟩
  rcases hT y₀ hy₀ with ⟨z₀, hz₀⟩
  have hUT : (⋃ y ∈ Y, T y).Nonempty := ⟨z₀, Set.mem_biUnion hy₀ hz₀⟩
  rw [hausdorffEDist_singleton_right_le_iff hUT]
  intro z hz
  rcases Set.mem_iUnion₂.mp hz with ⟨y, hy, hzT⟩
  have h1 : edist z xStar ≤ hausdorffEDist (T y) {xStar} := by
    simpa only [infEDist_singleton] using
      infEDist_le_hausdorffEDist_of_mem (s := T y) (t := {xStar}) hzT
  have h2 : hausdorffEDist (S y) {xStar} ≤ hausdorffEDist (⋃ w ∈ Y, S w) {xStar} := by
    rw [hausdorffEDist_singleton_right_le_iff (hS y hy)]
    intro u hu
    simpa only [infEDist_singleton] using
      infEDist_le_hausdorffEDist_of_mem (s := ⋃ w ∈ Y, S w) (t := {xStar})
        (Set.mem_biUnion hy hu)
  exact h1.trans ((hc y hy).trans (mul_le_mul_right h2 c))

/-- Union contraction lemma against a target singleton $\{x^*\}$: if
$\widehat{d}_{\mathrm{H}}(T(y), \{x^*\}) \le c \cdot \widehat{d}(y, x^*)$ for all $y \in Y$,
then $\widehat{d}_{\mathrm{H}}\bigl(\bigcup_{y \in Y} T(y), \{x^*\}\bigr) \le
c \cdot \widehat{d}_{\mathrm{H}}(Y, \{x^*\})$. -/
theorem hausdorffEDist_iUnion_singleton_right_le {X : Type*} [PseudoEMetricSpace X]
    {Y : Set X} (hY : Y.Nonempty) {T : X → Set X} (hT : ∀ y ∈ Y, (T y).Nonempty)
    {xStar : X} {c : ℝ≥0∞} (hc : ∀ y ∈ Y, hausdorffEDist (T y) {xStar} ≤ c * edist y xStar) :
    hausdorffEDist (⋃ y ∈ Y, T y) {xStar} ≤ c * hausdorffEDist Y {xStar} := by
  rcases hY with ⟨y₀, hy₀⟩
  rcases hT y₀ hy₀ with ⟨z₀, hz₀⟩
  have hUT : (⋃ y ∈ Y, T y).Nonempty := ⟨z₀, Set.mem_biUnion hy₀ hz₀⟩
  rw [hausdorffEDist_singleton_right_le_iff hUT]
  intro z hz
  rcases Set.mem_iUnion₂.mp hz with ⟨y, hy, hzT⟩
  have h1 : edist z xStar ≤ hausdorffEDist (T y) {xStar} := by
    simpa only [infEDist_singleton] using
      infEDist_le_hausdorffEDist_of_mem (s := T y) (t := {xStar}) hzT
  have h2 : edist y xStar ≤ hausdorffEDist Y {xStar} := by
    simpa only [infEDist_singleton] using
      infEDist_le_hausdorffEDist_of_mem (s := Y) (t := {xStar}) hy
  exact h1.trans ((hc y hy).trans (mul_le_mul_right h2 c))

end SetGapAndHausdorff

/-! ### Cauchy–Toeplitz Discrete Convolution Lemma -/

section CauchyToeplitz

/-- **Cauchy–Toeplitz Convolution Lemma**: if $(a_n)_{n \ge 0}$ is a summable sequence of
nonnegative real numbers and $(b_n)_{n \ge 0}$ converges to $0$, then the discrete convolution
$\sum_{k=0}^n a_{n - k} b_k$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_sum_range_mul_zero_of_summable {a b : ℕ → ℝ} (ha₀ : ∀ n, 0 ≤ a n)
    (ha_sum : Summable a) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a (n - k) * b k) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hb 1 zero_lt_one
  set B : ℝ := 1 + ∑ k ∈ Finset.range N₀, |b k|
  have hb_bdd : ∀ n, |b n| ≤ B := fun n ↦ by
    by_cases hn : n < N₀
    · have hle : |b n| ≤ ∑ k ∈ Finset.range N₀, |b k| :=
        Finset.single_le_sum (f := fun k ↦ |b k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hn)
      linarith
    · have h1 := hN₀ n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero] at h1
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range N₀, |b k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
  have hB1 : 0 < B + 1 := by
    have hB0 : 0 ≤ B := (abs_nonneg (b 0)).trans (hb_bdd 0)
    linarith
  set S : ℝ := ∑' m : ℕ, a m
  have hS0 : 0 ≤ S := tsum_nonneg ha₀
  have hS1 : 0 < S + 1 := by linarith
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, a (m + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add a
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / (2 * (B + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hb (ε / (2 * (S + 1))) (by positivity)
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsplit : Finset.range (n + 1) =
      Finset.range N₂ ∪ Finset.Ico N₂ (n + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range N₂) (Finset.Ico N₂ (n + 1)) :=
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hk₁ hk₂; omega
  have habs : |∑ k ∈ Finset.range (n + 1), a (n - k) * b k| ≤
      (∑ k ∈ Finset.range N₂, a (n - k) * |b k|) +
        ∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k) * |b k| := by
    calc |∑ k ∈ Finset.range (n + 1), a (n - k) * b k|
        ≤ ∑ k ∈ Finset.range (n + 1), |a (n - k) * b k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), a (n - k) * |b k| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (ha₀ _)]
      _ = _ := by rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ Finset.range N₂, a (n - k) * |b k| < ε / 2 := by
    have hle1 : ∑ k ∈ Finset.range N₂, a (n - k) * |b k| ≤
        B * ∑ k ∈ Finset.range N₂, a (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hb_bdd k) (ha₀ _)
    have hshift : ∑ k ∈ Finset.range N₂, a (n - k) =
        ∑ m ∈ Finset.Ico (n + 1 - N₂) (n + 1), a m :=
      Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
        (fun m hm ↦ ⟨n - m, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega),
          by rw [Finset.mem_Ico] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    have hsub : ∑ m ∈ Finset.Ico (n + 1 - N₂) (n + 1), a m ≤ ∑' m : ℕ, a (m + N₁) := by
      have hre : ∑ m ∈ Finset.Ico (n + 1 - N₂) (n + 1), a m =
          ∑ t ∈ Finset.range N₂, a ((n + 1 - N₂ - N₁ + t) + N₁) := by
        refine Finset.sum_bij (fun m _ ↦ m - (n + 1 - N₂))
          (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
          (fun m₁ hm₁ m₂ hm₂ heq ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
          (fun t ht ↦ ⟨(n + 1 - N₂) + t, Finset.mem_Ico.mpr
            (by rw [Finset.mem_range] at ht; omega), by omega⟩)
          fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        congr 1; omega
      rw [hre]
      have hsumm : Summable (fun t : ℕ ↦ a (t + N₁)) :=
        ha_sum.comp_injective (add_left_injective N₁)
      have hinj : Function.Injective (fun t : ℕ ↦ n + 1 - N₂ - N₁ + t) := add_right_injective _
      have himg : ∑ t ∈ Finset.range N₂, a ((n + 1 - N₂ - N₁ + t) + N₁) =
          ∑ m ∈ (Finset.range N₂).image (fun t ↦ n + 1 - N₂ - N₁ + t), a (m + N₁) := by
        symm
        exact Finset.sum_image (f := fun m ↦ a (m + N₁)) fun x _ y _ hxy ↦ hinj hxy
      rw [himg]
      exact hsumm.sum_le_tsum _ fun m _ ↦ ha₀ _
    have hlt_tail : ∑' m : ℕ, a (m + N₁) < ε / (2 * (B + 1)) := by
      have h1 := hN₁ N₁ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦ ha₀ (m + N₁))] at h1
      exact h1
    have hB0 : 0 ≤ B := (abs_nonneg (b 0)).trans (hb_bdd 0)
    have hlt_B : B * ∑ k ∈ Finset.range N₂, a (n - k) ≤ B * ∑' m : ℕ, a (m + N₁) :=
      mul_le_mul_of_nonneg_left (hshift.symm ▸ hsub) hB0
    have hlt2 : B * ∑' m : ℕ, a (m + N₁) < (B + 1) * (ε / (2 * (B + 1))) := by
      have hpos_t : 0 ≤ ∑' m : ℕ, a (m + N₁) := tsum_nonneg fun m ↦ ha₀ _
      calc B * ∑' m : ℕ, a (m + N₁)
          ≤ (B + 1) * ∑' m : ℕ, a (m + N₁) := by nlinarith
        _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_left hlt_tail hB1
    have heq2 : (B + 1) * (ε / (2 * (B + 1))) = ε / 2 := by field_simp [hB1.ne']
    linarith
  have htail : ∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k) * |b k| ≤ ε / 2 := by
    have hle1 : ∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k) * |b k| ≤
        (∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k)) * (ε / (2 * (S + 1))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hbk := hN₂ k hk.1
      rw [Real.dist_eq, sub_zero] at hbk
      exact mul_le_mul_of_nonneg_left hbk.le (ha₀ _)
    have hsum_le_S : ∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k) ≤ S := by
      have himg : ∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k) =
          ∑ m ∈ (Finset.Ico N₂ (n + 1)).image (fun k ↦ n - k), a m := by
        symm
        refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
        rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
        omega
      rw [himg]
      exact ha_sum.sum_le_tsum _ fun m _ ↦ ha₀ m
    calc ∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k) * |b k|
        ≤ (∑ k ∈ Finset.Ico N₂ (n + 1), a (n - k)) * (ε / (2 * (S + 1))) := hle1
      _ ≤ S * (ε / (2 * (S + 1))) := mul_le_mul_of_nonneg_right hsum_le_S (by positivity)
      _ ≤ (S + 1) * (ε / (2 * (S + 1))) := by nlinarith [show 0 < ε / (2 * (S + 1)) by positivity]
      _ = ε / 2 := by field_simp [hS1.ne']
  linarith

end CauchyToeplitz

/-! ### Multivalued Picard Operators, Strong Retraction-Displacement, and Ćirić Contractions -/

section MultivaluedPicardDefs

variable {X : Type*} [MetricSpace X]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is a *multivalued Picard operator* if there
exists $x^* \in X$ such that $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{x^*\}$ and
$T^n(x) \xrightarrow{H} \{x^*\}$ as $n \to \infty$ for all $x \in X$. -/
def IsMultivaluedPicard (T : X → Set X) : Prop :=
  ∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
    Function.multivaluedFixedPoints T = {xStar} ∧
    ∀ x : X, Tendsto (fun n ↦ hausdorffEDist (Function.setValuedIter T n x) {xStar}) atTop (𝓝 0)

/-- Definitional unfolding of `Metric.IsMultivaluedPicard`. -/
lemma isMultivaluedPicard_def (T : X → Set X) :
    IsMultivaluedPicard T =
      (∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
        Function.multivaluedFixedPoints T = {xStar} ∧
        ∀ x : X, Tendsto (fun n ↦ hausdorffEDist (Function.setValuedIter T n x) {xStar})
          atTop (𝓝 0)) := rfl

/-- Characterization of `Metric.IsMultivaluedPicard`. -/
@[grind =]
lemma isMultivaluedPicard_iff {T : X → Set X} :
    IsMultivaluedPicard T ↔
      ∃ xStar : X, Function.strictMultivaluedFixedPoints T = {xStar} ∧
        Function.multivaluedFixedPoints T = {xStar} ∧
        ∀ x : X, Tendsto (fun n ↦ hausdorffEDist (Function.setValuedIter T n x) {xStar})
          atTop (𝓝 0) := Iff.rfl

/-- A multivalued Picard operator $T$ satisfies the *$\Psi$-strong retraction-displacement
condition* (`Ψ`-MP) if $\Psi : \mathbb{R} \to \mathbb{R}$ is monotone on $[0, \infty)$, continuous
from the right at $0$ with $\Psi(0) = 0$, and $d(x, x^*) \le \Psi(D(x, T(x)))$ for every
$x^* \in \mathrm{SFix}(T)$ and $x \in X$. -/
def IsPsiMultivaluedPicard (T : X → Set X) (Ψ : ℝ → ℝ) : Prop :=
  IsMultivaluedPicard T ∧ MonotoneOn Ψ (Set.Ici 0) ∧
    ContinuousWithinAt Ψ (Set.Ici 0) 0 ∧ Ψ 0 = 0 ∧
    ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      dist x xStar ≤ Ψ (infDist x (T x))

/-- Definitional unfolding of `Metric.IsPsiMultivaluedPicard`. -/
lemma isPsiMultivaluedPicard_def (T : X → Set X) (Ψ : ℝ → ℝ) :
    IsPsiMultivaluedPicard T Ψ =
      (IsMultivaluedPicard T ∧ MonotoneOn Ψ (Set.Ici 0) ∧
        ContinuousWithinAt Ψ (Set.Ici 0) 0 ∧ Ψ 0 = 0 ∧
        ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
          dist x xStar ≤ Ψ (infDist x (T x))) := rfl

/-- Characterization of `Metric.IsPsiMultivaluedPicard`. -/
@[grind =]
lemma isPsiMultivaluedPicard_iff {T : X → Set X} {Ψ : ℝ → ℝ} :
    IsPsiMultivaluedPicard T Ψ ↔
      IsMultivaluedPicard T ∧ MonotoneOn Ψ (Set.Ici 0) ∧
        ContinuousWithinAt Ψ (Set.Ici 0) 0 ∧ Ψ 0 = 0 ∧
        ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
          dist x xStar ≤ Ψ (infDist x (T x)) := Iff.rfl

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is a *multivalued quasi-contraction* if
$\mathrm{SFix}(T) \neq \emptyset$ and there exists $l \in (0, 1)$ such that
$\widehat{d}_{\mathrm{H}}(T(x), \{x^*\}) \le l \, \widehat{d}(x, x^*)$ for all
$x^* \in \mathrm{SFix}(T)$ and $x \in X$. -/
def IsMultivaluedQuasiContraction (T : X → Set X) : Prop :=
  (Function.strictMultivaluedFixedPoints T).Nonempty ∧
    ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      hausdorffEDist (T x) {xStar} ≤ ENNReal.ofReal l * edist x xStar

/-- Definitional unfolding of `Metric.IsMultivaluedQuasiContraction`. -/
lemma isMultivaluedQuasiContraction_def (T : X → Set X) :
    IsMultivaluedQuasiContraction T =
      ((Function.strictMultivaluedFixedPoints T).Nonempty ∧
        ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
          hausdorffEDist (T x) {xStar} ≤ ENNReal.ofReal l * edist x xStar) := rfl

/-- Characterization of `Metric.IsMultivaluedQuasiContraction`. -/
@[grind =]
lemma isMultivaluedQuasiContraction_iff {T : X → Set X} :
    IsMultivaluedQuasiContraction T ↔
      (Function.strictMultivaluedFixedPoints T).Nonempty ∧
        ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
          hausdorffEDist (T x) {xStar} ≤ ENNReal.ofReal l * edist x xStar := Iff.rfl

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is a *weak multivalued quasi-contraction* if
$\mathrm{SFix}(T) \neq \emptyset$ and there exists $l \in (0, 1)$ such that
$\widehat{D}(x^*, T(x)) \le l \, \widehat{d}(x, x^*)$ for all
$x^* \in \mathrm{SFix}(T)$ and $x \in X$. -/
def IsWeakMultivaluedQuasiContraction (T : X → Set X) : Prop :=
  (Function.strictMultivaluedFixedPoints T).Nonempty ∧
    ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
      infEDist xStar (T x) ≤ ENNReal.ofReal l * edist x xStar

/-- Definitional unfolding of `Metric.IsWeakMultivaluedQuasiContraction`. -/
lemma isWeakMultivaluedQuasiContraction_def (T : X → Set X) :
    IsWeakMultivaluedQuasiContraction T =
      ((Function.strictMultivaluedFixedPoints T).Nonempty ∧
        ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
          infEDist xStar (T x) ≤ ENNReal.ofReal l * edist x xStar) := rfl

/-- Characterization of `Metric.IsWeakMultivaluedQuasiContraction`. -/
@[grind =]
lemma isWeakMultivaluedQuasiContraction_iff {T : X → Set X} :
    IsWeakMultivaluedQuasiContraction T ↔
      (Function.strictMultivaluedFixedPoints T).Nonempty ∧
        ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ xStar ∈ Function.strictMultivaluedFixedPoints T, ∀ x : X,
          infEDist xStar (T x) ≤ ENNReal.ofReal l * edist x xStar := Iff.rfl

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ satisfies the *multivalued Ćirić contraction
condition* with constants $\alpha, \beta, \gamma \ge 0$ and $\alpha + \beta + \gamma < 1$ if
every $T(x)$ is nonempty and
$\widehat{d}_{\mathrm{H}}(T(x), T(y)) \le \alpha\,\widehat{d}(x, y) + \beta\,\widehat{D}(x, T(y)) +
\gamma\,\widehat{D}(y, T(x))$ for all $x, y \in X$. -/
def IsMultivaluedCiricWith (α β γ : ℝ) (T : X → Set X) : Prop :=
  (∀ x, (T x).Nonempty) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ < 1 ∧
    ∀ x y : X, hausdorffEDist (T x) (T y) ≤
      ENNReal.ofReal α * edist x y + ENNReal.ofReal β * infEDist x (T y) +
        ENNReal.ofReal γ * infEDist y (T x)

/-- Definitional unfolding of `Metric.IsMultivaluedCiricWith`. -/
lemma isMultivaluedCiricWith_def (α β γ : ℝ) (T : X → Set X) :
    IsMultivaluedCiricWith α β γ T =
      ((∀ x, (T x).Nonempty) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ < 1 ∧
        ∀ x y : X, hausdorffEDist (T x) (T y) ≤
          ENNReal.ofReal α * edist x y + ENNReal.ofReal β * infEDist x (T y) +
            ENNReal.ofReal γ * infEDist y (T x)) := rfl

/-- Characterization of `Metric.IsMultivaluedCiricWith`. -/
@[grind =]
lemma isMultivaluedCiricWith_iff {α β γ : ℝ} {T : X → Set X} :
    IsMultivaluedCiricWith α β γ T ↔
      (∀ x, (T x).Nonempty) ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ < 1 ∧
        ∀ x y : X, hausdorffEDist (T x) (T y) ≤
          ENNReal.ofReal α * edist x y + ENNReal.ofReal β * infEDist x (T y) +
            ENNReal.ofReal γ * infEDist y (T x) := Iff.rfl

end MultivaluedPicardDefs

/-! ### Ćirić Fixed-Point, Iteration, and Retraction-Displacement Theorems -/

namespace IsMultivaluedCiricWith

variable {X : Type*} [MetricSpace X] {α β γ : ℝ} {T : X → Set X}

/-- Pointwise nonemptiness of a Ćirić operator. -/
lemma nonempty (hT : IsMultivaluedCiricWith α β γ T) (x : X) : (T x).Nonempty := hT.1 x

/-- Nonnegativity of $\alpha$. -/
lemma alpha_nonneg (hT : IsMultivaluedCiricWith α β γ T) : 0 ≤ α := hT.2.1

/-- Nonnegativity of $\beta$. -/
lemma beta_nonneg (hT : IsMultivaluedCiricWith α β γ T) : 0 ≤ β := hT.2.2.1

/-- Nonnegativity of $\gamma$. -/
lemma gamma_nonneg (hT : IsMultivaluedCiricWith α β γ T) : 0 ≤ γ := hT.2.2.2.1

/-- Strict contraction sum bound $\alpha + \beta + \gamma < 1$. -/
lemma sum_lt_one (hT : IsMultivaluedCiricWith α β γ T) : α + β + γ < 1 := hT.2.2.2.2.1

/-- Any two values of a Ćirić operator have finite extended Hausdorff distance. -/
theorem hausdorffEDist_ne_top (hT : IsMultivaluedCiricWith α β γ T) (x y : X) :
    hausdorffEDist (T x) (T y) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (hT.2.2.2.2.2 x y)
  have h1 : ENNReal.ofReal α * edist x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top x y)
  have h2 : ENNReal.ofReal β * infEDist x (T y) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (infEDist_ne_top (hT.nonempty y))
  have h3 : ENNReal.ofReal γ * infEDist y (T x) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (infEDist_ne_top (hT.nonempty x))
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h3⟩

/-- Real-valued Hausdorff contraction inequality deduced from `Metric.IsMultivaluedCiricWith`. -/
theorem hausdorffDist_le (hT : IsMultivaluedCiricWith α β γ T) (x y : X) :
    hausdorffDist (T x) (T y) ≤ α * dist x y + β * infDist x (T y) + γ * infDist y (T x) := by
  have hfin : ENNReal.ofReal (α * dist x y + β * infDist x (T y) + γ * infDist y (T x)) =
      ENNReal.ofReal α * edist x y + ENNReal.ofReal β * infEDist x (T y) +
        ENNReal.ofReal γ * infEDist y (T x) := by
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hT.alpha_nonneg dist_nonneg)
        (mul_nonneg hT.beta_nonneg infDist_nonneg)) (mul_nonneg hT.gamma_nonneg infDist_nonneg),
      ENNReal.ofReal_add (mul_nonneg hT.alpha_nonneg dist_nonneg)
        (mul_nonneg hT.beta_nonneg infDist_nonneg),
      ENNReal.ofReal_mul hT.alpha_nonneg, ENNReal.ofReal_mul hT.beta_nonneg,
      ENNReal.ofReal_mul hT.gamma_nonneg, ← edist_dist,
      infDist, ENNReal.ofReal_toReal (infEDist_ne_top (hT.nonempty y)),
      infDist, ENNReal.ofReal_toReal (infEDist_ne_top (hT.nonempty x))]
  have hle : hausdorffEDist (T x) (T y) ≤
      ENNReal.ofReal (α * dist x y + β * infDist x (T y) + γ * infDist y (T x)) := by
    simpa only [hfin] using hT.2.2.2.2.2 x y
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (add_nonneg (mul_nonneg hT.alpha_nonneg dist_nonneg)
      (mul_nonneg hT.beta_nonneg infDist_nonneg))
      (mul_nonneg hT.gamma_nonneg infDist_nonneg)) hle

end IsMultivaluedCiricWith

/-- Equivalence constructor for `Metric.IsMultivaluedCiricWith` from a real-valued Hausdorff
contraction inequality together with finite extended Hausdorff distance (in particular, satisfied by
every closed-bounded-valued or compact-valued mapping). -/
theorem isMultivaluedCiricWith_of_hausdorffDist {X : Type*} [MetricSpace X] {α β γ : ℝ}
    {T : X → Set X} (hT_ne : ∀ x, (T x).Nonempty)
    (hfin : ∀ x y : X, hausdorffEDist (T x) (T y) ≠ ⊤)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hdist : ∀ x y : X,
      hausdorffDist (T x) (T y) ≤ α * dist x y + β * infDist x (T y) + γ * infDist y (T x)) :
    IsMultivaluedCiricWith α β γ T := by
  refine ⟨hT_ne, hα, hβ, hγ, hsum, fun x y ↦ ?_⟩
  have h1 := ENNReal.ofReal_le_ofReal (hdist x y)
  rw [hausdorffDist, ENNReal.ofReal_toReal (hfin x y),
    ENNReal.ofReal_add (add_nonneg (mul_nonneg hα dist_nonneg) (mul_nonneg hβ infDist_nonneg))
      (mul_nonneg hγ infDist_nonneg),
    ENNReal.ofReal_add (mul_nonneg hα dist_nonneg) (mul_nonneg hβ infDist_nonneg),
    ENNReal.ofReal_mul hα, ENNReal.ofReal_mul hβ, ENNReal.ofReal_mul hγ,
    ← edist_dist, infDist, ENNReal.ofReal_toReal (infEDist_ne_top (hT_ne y)),
    infDist, ENNReal.ofReal_toReal (infEDist_ne_top (hT_ne x))] at h1
  exact h1

namespace IsMultivaluedCiricWith

variable {X : Type*} [MetricSpace X] {α β γ : ℝ} {T : X → Set X}

private lemma one_sub_gamma_pos (hT : IsMultivaluedCiricWith α β γ T) : 0 < 1 - γ := by
  linarith [hT.alpha_nonneg, hT.beta_nonneg, hT.sum_lt_one]

private lemma coeff_lt_one (hT : IsMultivaluedCiricWith α β γ T) : (α + β) / (1 - γ) < 1 :=
  (div_lt_one hT.one_sub_gamma_pos).mpr (by linarith [hT.sum_lt_one])

private lemma coeff_nonneg (hT : IsMultivaluedCiricWith α β γ T) : 0 ≤ (α + β) / (1 - γ) :=
  div_nonneg (add_nonneg hT.alpha_nonneg hT.beta_nonneg) hT.one_sub_gamma_pos.le

/-- **Quasi-contractive bound around a strict fixed point** (Ćirić corollary): if $T$ is a
multivalued Ćirić contraction with constants $\alpha, \beta, \gamma$ and $x^* \in \mathrm{SFix}(T)$,
then $\widehat{d}_{\mathrm{H}}(T(x), \{x^*\}) \le \frac{\alpha + \beta}{1 - \gamma}
\widehat{d}(x, x^*)$ for all $x \in X$. -/
theorem hausdorffEDist_singleton_le (hT : IsMultivaluedCiricWith α β γ T) {xStar : X}
    (hxStar : Function.IsStrictMultivaluedFixedPt T xStar) (x : X) :
    hausdorffEDist (T x) {xStar} ≤ ENNReal.ofReal ((α + β) / (1 - γ)) * edist x xStar := by
  have hxStar_eq : T xStar = {xStar} := Function.isStrictMultivaluedFixedPt_iff.mp hxStar
  have h1γ : 0 < 1 - γ := hT.one_sub_gamma_pos
  have hineq : hausdorffEDist (T x) {xStar} ≤
      ENNReal.ofReal (α + β) * edist x xStar +
        ENNReal.ofReal γ * hausdorffEDist (T x) {xStar} := by
    have hcir := hT.2.2.2.2.2 x xStar
    rw [hxStar_eq, infEDist_singleton] at hcir
    have hinf_le : infEDist xStar (T x) ≤ hausdorffEDist (T x) {xStar} := by
      rw [hausdorffEDist_comm]
      exact infEDist_le_hausdorffEDist_of_mem (Set.mem_singleton xStar)
    calc hausdorffEDist (T x) {xStar}
        ≤ ENNReal.ofReal α * edist x xStar + ENNReal.ofReal β * edist x xStar +
            ENNReal.ofReal γ * infEDist xStar (T x) := hcir
      _ ≤ ENNReal.ofReal (α + β) * edist x xStar +
            ENNReal.ofReal γ * hausdorffEDist (T x) {xStar} := by
          rw [ENNReal.ofReal_add hT.alpha_nonneg hT.beta_nonneg, add_mul]
          exact add_le_add le_rfl (mul_le_mul_right hinf_le _)
  have hfin_lhs : hausdorffEDist (T x) {xStar} ≠ ⊤ := by
    simpa only [hxStar_eq] using hT.hausdorffEDist_ne_top x xStar
  have hfin_mul : ENNReal.ofReal γ * hausdorffEDist (T x) {xStar} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_lhs
  have hsplit : ENNReal.ofReal (1 - γ) * hausdorffEDist (T x) {xStar} +
      ENNReal.ofReal γ * hausdorffEDist (T x) {xStar} = hausdorffEDist (T x) {xStar} := by
    rw [← add_mul, ← ENNReal.ofReal_add h1γ.le hT.gamma_nonneg, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  have hsub : ENNReal.ofReal (1 - γ) * hausdorffEDist (T x) {xStar} ≤
      ENNReal.ofReal (α + β) * edist x xStar := by
    have hineq' : ENNReal.ofReal (1 - γ) * hausdorffEDist (T x) {xStar} +
        ENNReal.ofReal γ * hausdorffEDist (T x) {xStar} ≤
        ENNReal.ofReal (α + β) * edist x xStar +
          ENNReal.ofReal γ * hausdorffEDist (T x) {xStar} :=
      hsplit.symm ▸ hineq
    exact (ENNReal.add_le_add_iff_right hfin_mul).mp hineq'
  have hmul := mul_le_mul_right hsub (ENNReal.ofReal (1 - γ)⁻¹)
  have hcancel :
      ENNReal.ofReal (1 - γ)⁻¹ * (ENNReal.ofReal (1 - γ) * hausdorffEDist (T x) {xStar}) =
      hausdorffEDist (T x) {xStar} := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1γ.le), inv_mul_cancel₀ h1γ.ne',
      ENNReal.ofReal_one, one_mul]
  have hrhs : ENNReal.ofReal (1 - γ)⁻¹ * (ENNReal.ofReal (α + β) * edist x xStar) =
      ENNReal.ofReal ((α + β) / (1 - γ)) * edist x xStar := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1γ.le), inv_mul_eq_div]
  rwa [hcancel, hrhs] at hmul

/-- Any fixed point $y \in T(y)$ of a Ćirić operator coincides with any strict fixed point $x^*$. -/
theorem eq_of_isMultivaluedFixedPt (hT : IsMultivaluedCiricWith α β γ T) {xStar y : X}
    (hxStar : Function.IsStrictMultivaluedFixedPt T xStar)
    (hy : Function.IsMultivaluedFixedPt T y) :
    y = xStar := by
  have hk0 : 0 ≤ (α + β) / (1 - γ) := hT.coeff_nonneg
  have hk1 : (α + β) / (1 - γ) < 1 := hT.coeff_lt_one
  have hed : edist y xStar ≤ ENNReal.ofReal ((α + β) / (1 - γ)) * edist y xStar := by
    have h1 : edist y xStar ≤ hausdorffEDist (T y) {xStar} := by
      simpa only [infEDist_singleton] using
        infEDist_le_hausdorffEDist_of_mem (s := T y) (t := {xStar}) hy
    exact h1.trans (hT.hausdorffEDist_singleton_le hxStar y)
  have hdist : dist y xStar ≤ ((α + β) / (1 - γ)) * dist y xStar := by
    rw [edist_dist, ← ENNReal.ofReal_mul hk0] at hed
    have htr := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk0 dist_nonneg) hed
    rwa [ENNReal.toReal_ofReal dist_nonneg] at htr
  exact dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := y) (y := xStar)]) dist_nonneg)

/-- Strict fixed-point uniqueness: $\mathrm{SFix}(T) = \{x^*\}$ whenever
$x^* \in \mathrm{SFix}(T)$. -/
theorem strictMultivaluedFixedPoints_eq_singleton (hT : IsMultivaluedCiricWith α β γ T)
    {xStar : X} (hxStar : Function.IsStrictMultivaluedFixedPt T xStar) :
    Function.strictMultivaluedFixedPoints T = {xStar} :=
  Set.ext fun _ ↦ ⟨fun hy ↦ hT.eq_of_isMultivaluedFixedPt hxStar
      (Function.IsStrictMultivaluedFixedPt.isMultivaluedFixedPt hy),
    fun hy ↦ hy.symm ▸ hxStar⟩

/-- Fixed-point and strict fixed-point coincidence: $\mathrm{Fix}(T) = \{x^*\}$ whenever
$x^* \in \mathrm{SFix}(T)$. -/
theorem multivaluedFixedPoints_eq_singleton (hT : IsMultivaluedCiricWith α β γ T) {xStar : X}
    (hxStar : Function.IsStrictMultivaluedFixedPt T xStar) :
    Function.multivaluedFixedPoints T = {xStar} :=
  Set.ext fun _ ↦ ⟨fun hy ↦ hT.eq_of_isMultivaluedFixedPt hxStar hy,
    fun hy ↦ hy.symm ▸ hxStar.isMultivaluedFixedPt⟩

/-- Quantitative geometric decay of set-valued iterates of a Ćirić operator:
$\widehat{d}_{\mathrm{H}}(T^n(x), \{x^*\}) \le
\bigl(\frac{\alpha + \beta}{1 - \gamma}\bigr)^n \widehat{d}(x, x^*)$. -/
theorem hausdorffEDist_setValuedIter_le (hT : IsMultivaluedCiricWith α β γ T) {xStar : X}
    (hxStar : Function.IsStrictMultivaluedFixedPt T xStar) (n : ℕ) (x : X) :
    hausdorffEDist (Function.setValuedIter T n x) {xStar} ≤
      ENNReal.ofReal ((α + β) / (1 - γ)) ^ n * edist x xStar := by
  induction n with
  | zero => simp [hausdorffEDist_singleton]
  | succ m ih =>
    rw [Function.setValuedIter_succ, pow_succ', mul_assoc]
    exact (hausdorffEDist_iUnion_singleton_right_le
      (Function.setValuedIter_nonempty hT.nonempty m x) (fun y _ ↦ hT.nonempty y)
      (fun y _ ↦ hT.hausdorffEDist_singleton_le hxStar y)).trans (mul_le_mul_right ih _)

/-- Convergence of set-valued iterates $T^n(x) \xrightarrow{H} \{x^*\}$ for a Ćirić operator with
$x^* \in \mathrm{SFix}(T)$. -/
theorem tendsto_setValuedIter (hT : IsMultivaluedCiricWith α β γ T) {xStar : X}
    (hxStar : Function.IsStrictMultivaluedFixedPt T xStar) (x : X) :
    Tendsto (fun n ↦ hausdorffEDist (Function.setValuedIter T n x) {xStar}) atTop (𝓝 0) := by
  have hk1 : ENNReal.ofReal ((α + β) / (1 - γ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hT.coeff_lt_one
  have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((α + β) / (1 - γ)) ^ n * edist x xStar)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hk1)
      (Or.inr (edist_ne_top x xStar)) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ ↦ zero_le)
    fun n ↦ hT.hausdorffEDist_setValuedIter_le hxStar n x

/-- **Retraction–displacement inequality** for a Ćirić operator with strict fixed point $x^*$:
there exists $\xi \in (0, 1)$ such that
$d(x, x^*) \le \frac{1 + \gamma}{(1 - \alpha - \beta)\xi} D(x, T(x))$ for all $x \in X$. -/
theorem retraction_displacement (hT : IsMultivaluedCiricWith α β γ T) {xStar : X}
    (hxStar : Function.IsStrictMultivaluedFixedPt T xStar) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
      dist x xStar ≤ (1 + γ) / ((1 - α - β) * ξ) * infDist x (T x) := by
  have hsum : α + β + γ < 1 := hT.sum_lt_one
  have h1ab : 0 < 1 - α - β := by linarith [hT.gamma_nonneg]
  have h1abg : 0 < 1 - α - β - γ := by linarith
  refine ⟨(1 - α - β - γ) / (2 * (1 - α - β)),
    ⟨div_pos h1abg (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith [hT.gamma_nonneg])⟩,
    fun x ↦ ?_⟩
  have hed : edist x xStar ≤ infEDist x (T x) + hausdorffEDist (T x) {xStar} :=
    edist_le_of_infEDist_add_hausdorffEDist_singleton (T x) x xStar
  have h2 := hed.trans (add_le_add le_rfl (hT.hausdorffEDist_singleton_le hxStar x))
  have hreal : dist x xStar ≤ infDist x (T x) + ((α + β) / (1 - γ)) * dist x xStar := by
    have h2' : ENNReal.ofReal (dist x xStar) ≤
        ENNReal.ofReal (infDist x (T x) + ((α + β) / (1 - γ)) * dist x xStar) := by
      rw [← edist_dist,
        ENNReal.ofReal_add infDist_nonneg (mul_nonneg hT.coeff_nonneg dist_nonneg),
        ENNReal.ofReal_mul hT.coeff_nonneg, ← edist_dist,
        infDist, ENNReal.ofReal_toReal (infEDist_ne_top (hT.nonempty x))]
      exact h2
    have hr := ENNReal.toReal_le_of_le_ofReal
      (add_nonneg infDist_nonneg (mul_nonneg hT.coeff_nonneg dist_nonneg)) h2'
    rwa [ENNReal.toReal_ofReal dist_nonneg] at hr
  have h1γ : 0 < 1 - γ := hT.one_sub_gamma_pos
  have hmul := mul_le_mul_of_nonneg_left hreal h1γ.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1γ.ne'] at hmul
  have hbase : dist x xStar ≤ (1 - γ) / (1 - α - β - γ) * infDist x (T x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1abg]
    linarith
  have hconst : (1 - γ) / (1 - α - β - γ) ≤
      (1 + γ) / ((1 - α - β) * ((1 - α - β - γ) / (2 * (1 - α - β)))) := by
    have hsimp : (1 - α - β) * ((1 - α - β - γ) / (2 * (1 - α - β))) =
        (1 - α - β - γ) / 2 := by field_simp [h1ab.ne']
    rw [hsimp, div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h1abg.le
    linarith [hT.gamma_nonneg]
  exact hbase.trans (mul_le_mul_of_nonneg_right hconst infDist_nonneg)

/-- Every Ćirić operator with a strict fixed point is a multivalued Picard operator. -/
theorem isMultivaluedPicard (hT : IsMultivaluedCiricWith α β γ T)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) :
    IsMultivaluedPicard T := by
  rcases hsfix with ⟨xStar, hxStar⟩
  exact ⟨xStar, hT.strictMultivaluedFixedPoints_eq_singleton hxStar,
    hT.multivaluedFixedPoints_eq_singleton hxStar, hT.tendsto_setValuedIter hxStar⟩

/-- Every Ćirić operator with a strict fixed point is a $\Psi$-multivalued Picard operator with
linear gauge $\Psi(t) = \frac{1 + \gamma}{(1 - \alpha - \beta)\xi} t$. -/
theorem isPsiMultivaluedPicard (hT : IsMultivaluedCiricWith α β γ T)
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) :
    ∃ Ψ : ℝ → ℝ, IsPsiMultivaluedPicard T Ψ := by
  rcases hsfix with ⟨xStar, hxStar⟩
  rcases hT.retraction_displacement hxStar with ⟨ξ, hξ, hretr⟩
  have h1ab : 0 < 1 - α - β := by linarith [hT.gamma_nonneg, hT.sum_lt_one]
  set C : ℝ := (1 + γ) / ((1 - α - β) * ξ)
  have hC0 : 0 ≤ C := div_nonneg (by linarith [hT.gamma_nonneg]) (mul_pos h1ab hξ.1).le
  refine ⟨fun t ↦ C * t, hT.isMultivaluedPicard ⟨xStar, hxStar⟩, ?_, ?_, by simp, ?_⟩
  · intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left hab hC0
  · exact (continuous_const.mul continuous_id).continuousWithinAt
  · intro y hy x
    have hy_eq : y = xStar :=
      (Set.mem_singleton_iff.mp ((hT.strictMultivaluedFixedPoints_eq_singleton hxStar) ▸ hy))
    exact hy_eq ▸ hretr x

end IsMultivaluedCiricWith

/-! ### Non-Banach Ćirić Witness and Non-Contractive Obstruction on $\mathbb{R}$ -/

section Witnesses

/-- Quadratic interval correspondence $T(x) = [-x^2, x^2]$ on $[-5/9, 5/9] \subseteq \mathbb{R}$. -/
def ciricSqWitnessMap (x : Set.Icc (-5 / 9 : ℝ) (5 / 9)) : Set (Set.Icc (-5 / 9 : ℝ) (5 / 9)) :=
  {y | (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2)}

private lemma sq_le_five_ninths {x : ℝ} (hx : x ∈ Set.Icc (-5 / 9 : ℝ) (5 / 9)) :
    x ^ 2 ≤ 5 / 9 := by
  have habs : |x| ≤ 5 / 9 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith [abs_nonneg x]

/-- Membership characterization for `Metric.ciricSqWitnessMap`. -/
@[simp, grind =]
lemma mem_ciricSqWitnessMap_iff {x y : Set.Icc (-5 / 9 : ℝ) (5 / 9)} :
    y ∈ ciricSqWitnessMap x ↔ (y : ℝ) ∈ Set.Icc (-(x : ℝ) ^ 2) ((x : ℝ) ^ 2) := Iff.rfl

private lemma ciricSqWitnessMap_nonempty (x : Set.Icc (-5 / 9 : ℝ) (5 / 9)) :
    (ciricSqWitnessMap x).Nonempty :=
  ⟨⟨0, by norm_num⟩, by dsimp [ciricSqWitnessMap]; constructor <;> nlinarith⟩

private lemma hausdorffDist_ciricSqWitnessMap (x y : Set.Icc (-5 / 9 : ℝ) (5 / 9)) :
    hausdorffDist (ciricSqWitnessMap x) (ciricSqWitnessMap y) ≤ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2| := by
  refine hausdorffDist_le_of_mem_dist (abs_nonneg _) ?_ ?_
  · intro u hu
    by_cases hxy : (x : ℝ) ^ 2 ≤ (y : ℝ) ^ 2
    · exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp⟩
    · push Not at hxy
      set z : ℝ := min ((y : ℝ) ^ 2) (max (-(y : ℝ) ^ 2) (u : ℝ))
      have hz_mem : z ∈ Set.Icc (-5 / 9 : ℝ) (5 / 9) := by
        have hysq : (y : ℝ) ^ 2 ≤ 5 / 9 := sq_le_five_ninths y.property
        constructor
        · exact le_min (by linarith [sq_nonneg (y : ℝ)]) (le_max_of_le_left (by linarith))
        · exact min_le_of_left_le hysq
      refine ⟨⟨z, hz_mem⟩, ?_, ?_⟩
      · constructor
        · exact le_min (by linarith [sq_nonneg (y : ℝ)]) (le_max_left _ _)
        · exact min_le_left _ _
      · rw [Subtype.dist_eq, Real.dist_eq]
        dsimp [z]
        rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        rcases le_total (-(y : ℝ) ^ 2) (u : ℝ) with hlo | hlo
        · rw [max_eq_right hlo]
          rcases le_total (u : ℝ) ((y : ℝ) ^ 2) with hhi | hhi
          · rw [min_eq_right hhi, sub_self, abs_zero]
            exact sub_nonneg.mpr hxy.le
          · rw [min_eq_left hhi, abs_of_nonneg (sub_nonneg.mpr hhi)]
            linarith [hu.2]
        · rw [max_eq_left hlo, min_eq_right (by linarith [sq_nonneg (y : ℝ)]),
            abs_of_nonpos (sub_nonpos.mpr hlo)]
          linarith [hu.1]
  · intro v hv
    by_cases hyx : (y : ℝ) ^ 2 ≤ (x : ℝ) ^ 2
    · exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, by simp⟩
    · push Not at hyx
      set z : ℝ := min ((x : ℝ) ^ 2) (max (-(x : ℝ) ^ 2) (v : ℝ))
      have hz_mem : z ∈ Set.Icc (-5 / 9 : ℝ) (5 / 9) := by
        have hxsq : (x : ℝ) ^ 2 ≤ 5 / 9 := sq_le_five_ninths x.property
        exact ⟨le_min (by linarith [sq_nonneg (x : ℝ)]) (le_max_of_le_left (by linarith)),
          min_le_of_left_le hxsq⟩
      refine ⟨⟨z, hz_mem⟩, ⟨le_min (by linarith [sq_nonneg (x : ℝ)]) (le_max_left _ _),
        min_le_left _ _⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp [z]
      rw [abs_sub_comm ((x : ℝ) ^ 2) ((y : ℝ) ^ 2), abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      rcases le_total (-(x : ℝ) ^ 2) (v : ℝ) with hlo | hlo
      · rw [max_eq_right hlo]
        rcases le_total (v : ℝ) ((x : ℝ) ^ 2) with hhi | hhi
        · rw [min_eq_right hhi, sub_self, abs_zero]
          exact sub_nonneg.mpr hyx.le
        · rw [min_eq_left hhi, abs_of_nonneg (sub_nonneg.mpr hhi)]
          linarith [hv.2]
      · rw [max_eq_left hlo, min_eq_right (by linarith [sq_nonneg (x : ℝ)]),
          abs_of_nonpos (sub_nonpos.mpr hlo)]
        linarith [hv.1]

private lemma infDist_ciricSqWitnessMap_ge (x y : Set.Icc (-5 / 9 : ℝ) (5 / 9)) :
    |(x : ℝ)| - (y : ℝ) ^ 2 ≤ infDist x (ciricSqWitnessMap y) := by
  refine (le_infDist (ciricSqWitnessMap_nonempty y)).mpr fun z hz ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  have hz_abs : |(z : ℝ)| ≤ (y : ℝ) ^ 2 := abs_le.mpr hz
  linarith [abs_sub_abs_le_abs_sub (x : ℝ) (z : ℝ)]

private lemma ciricSqWitnessMap_ineq_ordered {x y : Set.Icc (-5 / 9 : ℝ) (5 / 9)}
    (hxy : |(y : ℝ)| ≤ |(x : ℝ)|) :
    hausdorffDist (ciricSqWitnessMap x) (ciricSqWitnessMap y) ≤
      (3 / 4 : ℝ) * dist x y + (1 / 10 : ℝ) * infDist x (ciricSqWitnessMap y) +
        (1 / 10 : ℝ) * infDist y (ciricSqWitnessMap x) := by
  set u : ℝ := |(x : ℝ)|
  set v : ℝ := |(y : ℝ)|
  have hv0 : 0 ≤ v := abs_nonneg _
  have hu_le : u ≤ 5 / 9 := abs_le.mpr ⟨by linarith [x.property.1], x.property.2⟩
  have huv_sq : (y : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := by
    simpa [u, v, sq_abs] using pow_le_pow_left₀ hv0 hxy 2
  have hH : hausdorffDist (ciricSqWitnessMap x) (ciricSqWitnessMap y) ≤ u ^ 2 - v ^ 2 := by
    refine (hausdorffDist_ciricSqWitnessMap x y).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr huv_sq), sq_abs, sq_abs]
  have hd : u - v ≤ dist x y := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_sub_abs_le_abs_sub (x : ℝ) (y : ℝ)
  have hD0 : 0 ≤ infDist y (ciricSqWitnessMap x) := infDist_nonneg
  by_cases hsum : u + v ≤ 3 / 4
  · calc hausdorffDist (ciricSqWitnessMap x) (ciricSqWitnessMap y)
        ≤ u ^ 2 - v ^ 2 := hH
      _ = (u + v) * (u - v) := by ring
      _ ≤ (3 / 4 : ℝ) * (u - v) := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hxy)
      _ ≤ (3 / 4 : ℝ) * dist x y := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ ≤ (3 / 4 : ℝ) * dist x y + (1 / 10 : ℝ) * infDist x (ciricSqWitnessMap y) +
            (1 / 10 : ℝ) * infDist y (ciricSqWitnessMap x) := by
          linarith [infDist_nonneg (x := x) (s := ciricSqWitnessMap y), hD0]
  · push Not at hsum
    have hu_gt : 3 / 8 < u := by linarith
    have hDx : u - v ^ 2 ≤ infDist x (ciricSqWitnessMap y) := by
      simpa [u, v, sq_abs] using infDist_ciricSqWitnessMap_ge x y
    have hsos : 0 ≤ (9 / 10 : ℝ) * (v - 5 / 12) ^ 2 +
        (5 / 9 - u) * (u - 53 / 180) + 76 / 10368 := by
      nlinarith [sq_nonneg (v - 5 / 12)]
    have hpoly : u ^ 2 - v ^ 2 ≤ (3 / 4 : ℝ) * (u - v) + (1 / 10 : ℝ) * (u - v ^ 2) := by
      linarith
    calc hausdorffDist (ciricSqWitnessMap x) (ciricSqWitnessMap y)
        ≤ u ^ 2 - v ^ 2 := hH
      _ ≤ (3 / 4 : ℝ) * (u - v) + (1 / 10 : ℝ) * (u - v ^ 2) := hpoly
      _ ≤ (3 / 4 : ℝ) * dist x y + (1 / 10 : ℝ) * infDist x (ciricSqWitnessMap y) +
            (1 / 10 : ℝ) * infDist y (ciricSqWitnessMap x) := by nlinarith

/-- Positive non-$\alpha$-contractive Ćirić witness: on $[-5/9, 5/9] \subseteq \mathbb{R}$,
$T(x) = [-x^2, x^2]$ satisfies `IsMultivaluedCiricWith (3/4) (1/10) (1/10)`. -/
theorem isMultivaluedCiricWith_ciricSqWitnessMap :
    IsMultivaluedCiricWith (3 / 4) (1 / 10) (1 / 10) ciricSqWitnessMap := by
  refine isMultivaluedCiricWith_of_hausdorffDist ciricSqWitnessMap_nonempty ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x y ↦ ?_
  · intro x y
    exact hausdorffEDist_ne_top_of_nonempty_of_bounded (ciricSqWitnessMap_nonempty x)
      (ciricSqWitnessMap_nonempty y) isBounded_of_compactSpace isBounded_of_compactSpace
  · rcases le_total |(y : ℝ)| |(x : ℝ)| with hxy | hyx
    · exact ciricSqWitnessMap_ineq_ordered hxy
    · rw [hausdorffDist_comm, dist_comm]
      linarith [ciricSqWitnessMap_ineq_ordered hyx]

private lemma isStrictMultivaluedFixedPt_ciricSqWitnessMap_zero :
    Function.IsStrictMultivaluedFixedPt ciricSqWitnessMap ⟨0, by norm_num⟩ := by
  rw [Function.isStrictMultivaluedFixedPt_iff]
  ext y
  rw [mem_ciricSqWitnessMap_iff, Set.mem_Icc, Set.mem_singleton_iff, Subtype.ext_iff]
  dsimp only
  norm_num
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Strict fixed-point locus of `Metric.ciricSqWitnessMap`: $\mathrm{SFix}(T) = \{0\}$. -/
theorem strictMultivaluedFixedPoints_ciricSqWitnessMap :
    Function.strictMultivaluedFixedPoints ciricSqWitnessMap = {⟨0, by norm_num⟩} :=
  isMultivaluedCiricWith_ciricSqWitnessMap.strictMultivaluedFixedPoints_eq_singleton
    isStrictMultivaluedFixedPt_ciricSqWitnessMap_zero

/-- Fixed-point locus of `Metric.ciricSqWitnessMap`: $\mathrm{Fix}(T) = \{0\}$. -/
theorem multivaluedFixedPoints_ciricSqWitnessMap :
    Function.multivaluedFixedPoints ciricSqWitnessMap = {⟨0, by norm_num⟩} :=
  isMultivaluedCiricWith_ciricSqWitnessMap.multivaluedFixedPoints_eq_singleton
    isStrictMultivaluedFixedPt_ciricSqWitnessMap_zero

/-- Positive witness for `Metric.IsMultivaluedPicard`: `Metric.ciricSqWitnessMap` is a
multivalued Picard operator. -/
theorem isMultivaluedPicard_ciricSqWitnessMap :
    IsMultivaluedPicard ciricSqWitnessMap :=
  isMultivaluedCiricWith_ciricSqWitnessMap.isMultivaluedPicard
    ⟨⟨0, by norm_num⟩, isStrictMultivaluedFixedPt_ciricSqWitnessMap_zero⟩

/-- Positive witness for `Metric.IsPsiMultivaluedPicard`: `Metric.ciricSqWitnessMap` is a
$\Psi$-multivalued Picard operator. -/
theorem exists_isPsiMultivaluedPicard_ciricSqWitnessMap :
    ∃ Ψ : ℝ → ℝ, IsPsiMultivaluedPicard ciricSqWitnessMap Ψ :=
  isMultivaluedCiricWith_ciricSqWitnessMap.isPsiMultivaluedPicard
    ⟨⟨0, by norm_num⟩, isStrictMultivaluedFixedPt_ciricSqWitnessMap_zero⟩

/-- Positive witness for `Metric.IsMultivaluedQuasiContraction`: `Metric.ciricSqWitnessMap` is a
multivalued quasi-contraction with constant $l = 17/18 \in (0, 1)$. -/
theorem isMultivaluedQuasiContraction_ciricSqWitnessMap :
    IsMultivaluedQuasiContraction ciricSqWitnessMap := by
  refine ⟨⟨⟨0, by norm_num⟩, isStrictMultivaluedFixedPt_ciricSqWitnessMap_zero⟩,
    17 / 18, ⟨by norm_num, by norm_num⟩, fun xStar hxStar x ↦ ?_⟩
  have hxStar_eq : xStar = ⟨0, by norm_num⟩ := by
    simpa [strictMultivaluedFixedPoints_ciricSqWitnessMap] using hxStar
  subst hxStar_eq
  simpa only [show ((3 / 4 : ℝ) + 1 / 10) / (1 - 1 / 10) = 17 / 18 by norm_num] using
    isMultivaluedCiricWith_ciricSqWitnessMap.hausdorffEDist_singleton_le
      isStrictMultivaluedFixedPt_ciricSqWitnessMap_zero x

/-- Positive witness for `Metric.IsWeakMultivaluedQuasiContraction`: `Metric.ciricSqWitnessMap` is a
weak multivalued quasi-contraction with constant $l = 17/18 \in (0, 1)$. -/
theorem isWeakMultivaluedQuasiContraction_ciricSqWitnessMap :
    IsWeakMultivaluedQuasiContraction ciricSqWitnessMap := by
  rcases isMultivaluedQuasiContraction_ciricSqWitnessMap with ⟨hsfix, l, hl, hle⟩
  refine ⟨hsfix, l, hl, fun xStar hxStar x ↦ ?_⟩
  have h1 : infEDist xStar (ciricSqWitnessMap x) ≤
      hausdorffEDist (ciricSqWitnessMap x) {xStar} := by
    rw [hausdorffEDist_comm]
    exact infEDist_le_hausdorffEDist_of_mem (Set.mem_singleton xStar)
  exact h1.trans (hle xStar hxStar x)

/-- Sharpness over Banach/Nadler contractions: `Metric.ciricSqWitnessMap` on $[-5/9, 5/9]$ is
not an $\alpha$-contraction for any $\alpha < 1$, witnessing strict inclusion into Ćirić
contractions. -/
theorem not_alphaContraction_ciricSqWitnessMap :
    ¬ ∃ α < (1 : ℝ), ∀ x y : Set.Icc (-5 / 9 : ℝ) (5 / 9),
      hausdorffDist (ciricSqWitnessMap x) (ciricSqWitnessMap y) ≤ α * dist x y := by
  rintro ⟨α, hα, hcontr⟩
  let x : Set.Icc (-5 / 9 : ℝ) (5 / 9) := ⟨5 / 9, by norm_num⟩
  let y : Set.Icc (-5 / 9 : ℝ) (5 / 9) := ⟨1 / 2, by norm_num⟩
  have hpt : (⟨(5 / 9 : ℝ) ^ 2, by constructor <;> norm_num⟩ :
      Set.Icc (-5 / 9 : ℝ) (5 / 9)) ∈ ciricSqWitnessMap x := by
    dsimp [ciricSqWitnessMap, x]; constructor <;> norm_num
  have h1 : (19 / 324 : ℝ) ≤ infDist (⟨(5 / 9 : ℝ) ^ 2, by constructor <;> norm_num⟩ :
      Set.Icc (-5 / 9 : ℝ) (5 / 9)) (ciricSqWitnessMap y) := by
    refine (le_infDist (ciricSqWitnessMap_nonempty y)).mpr fun z hz ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    have hz2 : (z : ℝ) ≤ (1 / 2 : ℝ) ^ 2 := hz.2
    rw [abs_of_nonneg (by dsimp; linarith)]
    dsimp; linarith
  have h2 : infDist (⟨(5 / 9 : ℝ) ^ 2, by constructor <;> norm_num⟩ :
      Set.Icc (-5 / 9 : ℝ) (5 / 9)) (ciricSqWitnessMap y) ≤
      hausdorffDist (ciricSqWitnessMap x) (ciricSqWitnessMap y) :=
    infDist_le_hausdorffDist_of_mem hpt <|
      hausdorffEDist_ne_top_of_nonempty_of_bounded (ciricSqWitnessMap_nonempty x)
        (ciricSqWitnessMap_nonempty y) isBounded_of_compactSpace isBounded_of_compactSpace
  have h3 := hcontr x y
  have hd : dist x y = 1 / 18 := by
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp [x, y]; norm_num
  rw [hd] at h3
  linarith

/-- Negative witness on $\mathbb{R}$: the translation $x \mapsto [x, x + 1]$ is not a multivalued
Ćirić contraction for any $\alpha, \beta, \gamma \ge 0$ with $\alpha + \beta + \gamma < 1$. -/
theorem not_isMultivaluedCiricWith_Icc_add :
    ¬ ∃ α β γ : ℝ, IsMultivaluedCiricWith α β γ (fun x : ℝ ↦ Set.Icc x (x + 1)) := by
  rintro ⟨α, β, γ, hT⟩
  have hne0 : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hne1 : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, le_rfl, by norm_num⟩
  have hfin : hausdorffEDist (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 2) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hne0 hne1 (isBounded_Icc 0 1) (isBounded_Icc 1 2)
  have hD01 : infDist (0 : ℝ) (Set.Icc (1 : ℝ) 2) = 1 := by
    refine le_antisymm ?_ ((le_infDist hne1).mpr fun y hy ↦ ?_)
    · calc infDist (0 : ℝ) (Set.Icc (1 : ℝ) 2)
          ≤ dist (0 : ℝ) 1 := infDist_le_dist_of_mem (x := (0 : ℝ)) ⟨le_rfl, by norm_num⟩
        _ = 1 := by norm_num
    · rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1]
  have hD10 : infDist (1 : ℝ) (Set.Icc (0 : ℝ) 1) = 0 :=
    infDist_zero_of_mem ⟨zero_le_one, le_rfl⟩
  have hH1 : 1 ≤ hausdorffDist (Set.Icc (0 : ℝ) 1) (Set.Icc (1 : ℝ) 2) := by
    have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simpa [hD01] using infDist_le_hausdorffDist_of_mem hmem hfin
  have hc1 := hT.hausdorffDist_le 0 1
  have hc2 := hT.hausdorffDist_le 1 0
  simp only [zero_add, one_add_one_eq_two] at hc1 hc2
  rw [hausdorffDist_comm, dist_comm] at hc2
  rw [hD01, hD10, show dist (0 : ℝ) 1 = 1 by norm_num] at hc1 hc2
  linarith [hT.alpha_nonneg, hT.beta_nonneg, hT.gamma_nonneg, hT.sum_lt_one]

end Witnesses

end Metric
