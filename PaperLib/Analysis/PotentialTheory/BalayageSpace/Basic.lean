module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Balayage Spaces: Lower Semicontinuous Regularization, Réduite, and Potentials

Foundational cone-theoretic potential theory on topological spaces following Bliedtner and Hansen
(*Potential Theory — An Analytic and Probabilistic Approach to Balayage*, Springer, 1986,
Chapter II) and Hansen (*Rev. Roumaine Math. Pures Appl.* **66**, 2021, 179–189). Starting from an
arbitrary topological space `X` and a cone `W : Set (X → ℝ≥0∞)` of `[0, ∞]`-valued functions, we
develop:

1. Pointwise lower semicontinuous regularization `PaperLib.MeasureTheory.lscRegularization`, the
   fine topology `PaperLib.MeasureTheory.fineTopology W`, and fine lower semicontinuous
   regularization `PaperLib.MeasureTheory.fineLscRegularization W`.
2. The réduite `PaperLib.MeasureTheory.reduite W f A` and balayage
   `PaperLib.MeasureTheory.balayage W f A`, together with monotonicity, idempotence on `A` for cone
   elements, `ℝ≥0`-homogeneity, and subadditivity.
3. Continuous real potentials `PaperLib.MeasureTheory.IsContinuousPotential`
   (`continuousPotentials W`), general potentials `PaperLib.MeasureTheory.IsPotential`, and the
   inclusion `PaperLib.MeasureTheory.IsContinuousPotential.isPotential`.
4. The Bliedtner–Hansen axiomatic class `PaperLib.MeasureTheory.IsBalayageSpace X W`, its
   order-algebraic stability (`iSup_mem_of_monotone`, `inf_mem`, `balayage_mem_of_mem`, convex-cone
   and `⊓`-closure of `continuousPotentials W`), and exact additivity of `reduite` on finite cone
   elements and on `continuousPotentials W` via Riesz decomposition
   (`reduite_add_continuousPotentials`).
5. Parametric Fatou lower semicontinuity of Lebesgue kernel integrals on first-countable spaces
   (`PaperLib.MeasureTheory.lowerSemicontinuous_lintegral`,
   `PaperLib.MeasureTheory.lowerSemicontinuous_lintegral_mul`) and continuity of nonnegative lower
   semicontinuous summands of a finite continuous function
   (`PaperLib.MeasureTheory.continuous_of_lowerSemicontinuous_add`).

## Main declarations

* `PaperLib.MeasureTheory.lscRegularization`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_lscRegularization`,
  `PaperLib.MeasureTheory.lscRegularization_le`,
  `PaperLib.MeasureTheory.LowerSemicontinuous.lscRegularization_eq`,
  `PaperLib.MeasureTheory.lscRegularization_mono`,
  `PaperLib.MeasureTheory.lscRegularization_inf_of_lowerSemicontinuous`.
* `PaperLib.MeasureTheory.fineTopology`, `PaperLib.MeasureTheory.fineTopology_le`,
  `PaperLib.MeasureTheory.continuous_fineTopology_of_mem`,
  `PaperLib.MeasureTheory.fineLscRegularization`.
* `PaperLib.MeasureTheory.reduite`, `PaperLib.MeasureTheory.balayage`,
  `PaperLib.MeasureTheory.reduite_le_of_mem`, `PaperLib.MeasureTheory.reduite_le_self_of_mem`,
  `PaperLib.MeasureTheory.reduite_eq_self_on`, `PaperLib.MeasureTheory.reduite_mono_fun`,
  `PaperLib.MeasureTheory.reduite_mono_set`, `PaperLib.MeasureTheory.reduite_zero`,
  `PaperLib.MeasureTheory.reduite_smul`, `PaperLib.MeasureTheory.reduite_add_le`.
* `PaperLib.MeasureTheory.IsContinuousPotential`, `PaperLib.MeasureTheory.continuousPotentials`,
  `PaperLib.MeasureTheory.IsPotential`, `PaperLib.MeasureTheory.IsContinuousPotential.isPotential`.
* `PaperLib.MeasureTheory.IsBalayageSpace`,
  `PaperLib.MeasureTheory.IsBalayageSpace.iSup_mem_of_monotone`,
  `PaperLib.MeasureTheory.IsBalayageSpace.inf_mem`, `PaperLib.MeasureTheory.balayage_mem_of_mem`,
  `PaperLib.MeasureTheory.IsBalayageSpace.reduite_zero`,
  `PaperLib.MeasureTheory.IsBalayageSpace.reduite_empty`,
  `PaperLib.MeasureTheory.IsBalayageSpace.reduite_smul`,
  `PaperLib.MeasureTheory.IsBalayageSpace.reduite_add_le`,
  `PaperLib.MeasureTheory.zero_mem_continuousPotentials`,
  `PaperLib.MeasureTheory.add_mem_continuousPotentials`,
  `PaperLib.MeasureTheory.smul_mem_continuousPotentials`,
  `PaperLib.MeasureTheory.inf_mem_continuousPotentials`,
  `PaperLib.MeasureTheory.isPotential_of_mem_continuousPotentials`,
  `PaperLib.MeasureTheory.reduite_add_of_mem_of_lt_top`,
  `PaperLib.MeasureTheory.reduite_add_continuousPotentials`.
* `PaperLib.MeasureTheory.lowerSemicontinuous_lintegral`,
  `PaperLib.MeasureTheory.lowerSemicontinuous_lintegral_mul`,
  `PaperLib.MeasureTheory.continuous_of_lowerSemicontinuous_add`.

## References

* Wolfhard Hansen, *Compactness of integral operators and uniform integrability on measure
  spaces*, arXiv:2201.09080 (2022) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

public section

/-! ### Lower Semicontinuous Regularization and Fine Topology -/

section LscRegularization

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise lower semicontinuous regularization $\hat{f}(x) = \liminf_{z \to x} f(z)$ of an
extended nonnegative function $f : X \to [0, \infty]$. -/
@[expose]
noncomputable def lscRegularization (f : X → ℝ≥0∞) : X → ℝ≥0∞ :=
  fun x ↦ Filter.liminf f (𝓝 x)

/-- Unfolding identity for `lscRegularization`. -/
lemma lscRegularization_def (f : X → ℝ≥0∞) :
    lscRegularization f = fun x ↦ Filter.liminf f (𝓝 x) := rfl

@[simp, grind =]
lemma lscRegularization_apply (f : X → ℝ≥0∞) (x : X) :
    lscRegularization f x = Filter.liminf f (𝓝 x) := rfl

/-- For every $f : X \to [0, \infty]$, its lower semicontinuous regularization $\hat{f}$ is
pointwise bounded above by $f$. -/
theorem lscRegularization_le (f : X → ℝ≥0∞) : lscRegularization f ≤ f := by
  intro x
  rw [lscRegularization_apply, Filter.liminf_eq]
  exact sSup_le fun a ha ↦ ha.self_of_nhds

/-- For every $f : X \to [0, \infty]$, its lower semicontinuous regularization $\hat{f}$ is lower
semicontinuous on $X$. -/
theorem lowerSemicontinuous_lscRegularization (f : X → ℝ≥0∞) :
    LowerSemicontinuous (lscRegularization f) := by
  intro x b hb
  rw [lscRegularization_apply] at hb
  obtain ⟨c, hbc, hcf⟩ := exists_between hb
  have hev : ∀ᶠ z in 𝓝 x, c < f z := eventually_lt_of_lt_liminf hcf
  obtain ⟨U, hUx, hUopen, hxU⟩ := eventually_nhds_iff.mp hev
  refine eventually_nhds_iff.mpr ⟨U, ?_, hUopen, hxU⟩
  intro y hyU
  refine hbc.trans_le ?_
  rw [lscRegularization_apply, Filter.liminf_eq]
  refine le_sSup ?_
  exact eventually_nhds_iff.mpr ⟨U, fun z hzU ↦ (hUx z hzU).le, hUopen, hyU⟩

/-- A function $f : X \to [0, \infty]$ that is already lower semicontinuous equals its lower
semicontinuous regularization. -/
theorem LowerSemicontinuous.lscRegularization_eq {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) : lscRegularization f = f :=
  le_antisymm (lscRegularization_le f) fun x ↦ hf.le_liminf x

@[simp, grind =]
lemma lscRegularization_idem (f : X → ℝ≥0∞) :
    lscRegularization (lscRegularization f) = lscRegularization f :=
  LowerSemicontinuous.lscRegularization_eq (lowerSemicontinuous_lscRegularization f)

@[simp]
lemma lscRegularization_const (c : ℝ≥0∞) :
    lscRegularization (fun _ : X ↦ c) = fun _ ↦ c :=
  LowerSemicontinuous.lscRegularization_eq lowerSemicontinuous_const

@[simp, grind =]
lemma lscRegularization_zero : lscRegularization (0 : X → ℝ≥0∞) = 0 :=
  LowerSemicontinuous.lscRegularization_eq lowerSemicontinuous_const

/-- Lower semicontinuous regularization is monotone with respect to the pointwise order. -/
theorem lscRegularization_mono {f g : X → ℝ≥0∞} (h : f ≤ g) :
    lscRegularization f ≤ lscRegularization g :=
  fun _ ↦ Filter.liminf_le_liminf (Eventually.of_forall h)

/-- For lower semicontinuous $f, g : X \to [0, \infty]$, the pointwise minimum $f \sqcap g$ is
fixed by `lscRegularization`. -/
theorem lscRegularization_inf_of_lowerSemicontinuous {f g : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    lscRegularization (f ⊓ g) = f ⊓ g :=
  LowerSemicontinuous.lscRegularization_eq (hf.inf hg)

end LscRegularization

section FineTopology

/-- The fine topology $\tau_f(\mathcal{W})$ generated by an ambient topology `t₀` on $X$ together
with a family `W` of functions $X \to [0, \infty]$: the coarsest topology refining `t₀` in which
every $w \in W$ is continuous. -/
@[expose, instance_reducible]
def fineTopology {X : Type*} [t₀ : TopologicalSpace X] (W : Set (X → ℝ≥0∞)) :
    TopologicalSpace X :=
  t₀ ⊓ ⨅ w ∈ W, TopologicalSpace.induced w inferInstance

/-- Unfolding identity for `fineTopology`. -/
lemma fineTopology_def {X : Type*} [t₀ : TopologicalSpace X] (W : Set (X → ℝ≥0∞)) :
    fineTopology W = t₀ ⊓ ⨅ w ∈ W, TopologicalSpace.induced w inferInstance := rfl

/-- The fine topology `fineTopology W` refines the ambient topology `t₀` (`fineTopology W ≤ t₀` in
the `TopologicalSpace` refinement order). -/
theorem fineTopology_le {X : Type*} [t₀ : TopologicalSpace X] (W : Set (X → ℝ≥0∞)) :
    fineTopology W ≤ t₀ :=
  inf_le_left

/-- Every set open in the ambient topology on $X$ is also open in `fineTopology W`. -/
theorem isOpen_fineTopology_of_isOpen {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    {U : Set X} (hU : IsOpen U) : @IsOpen X (fineTopology W) U :=
  fineTopology_le W U hU

/-- Every member $w \in W$ is continuous from $(X, \tau_f(W))$ into $[0, \infty]$. -/
theorem continuous_fineTopology_of_mem {X : Type*} [TopologicalSpace X] {W : Set (X → ℝ≥0∞)}
    {w : X → ℝ≥0∞} (hw : w ∈ W) :
    @Continuous X ℝ≥0∞ (fineTopology W) inferInstance w :=
  continuous_iff_le_induced.mpr <| inf_le_right.trans (iInf₂_le w hw)

/-- Fine lower semicontinuous regularization of $f : X \to [0, \infty]$, computed with respect to
`fineTopology W`. -/
@[expose]
noncomputable def fineLscRegularization {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) : X → ℝ≥0∞ :=
  @lscRegularization X (fineTopology W) f

/-- Unfolding identity for `fineLscRegularization`. -/
lemma fineLscRegularization_def {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) :
    fineLscRegularization W f = @lscRegularization X (fineTopology W) f := rfl

@[simp, grind =]
lemma fineLscRegularization_apply {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) (x : X) :
    fineLscRegularization W f x = Filter.liminf f (@nhds X (fineTopology W) x) := rfl

/-- Because `fineTopology W` refines the ambient topology, `lscRegularization f` is bounded above
by `fineLscRegularization W f`. -/
theorem lscRegularization_le_fineLscRegularization {X : Type*} [TopologicalSpace X]
    (W : Set (X → ℝ≥0∞)) (f : X → ℝ≥0∞) :
    lscRegularization f ≤ fineLscRegularization W f := by
  intro x
  rw [lscRegularization_apply, fineLscRegularization_apply, Filter.liminf_eq, Filter.liminf_eq]
  refine sSup_le_sSup fun a ha ↦ ?_
  exact ha.filter_mono (@nhds_mono X (fineTopology W) _ x (fineTopology_le W))

/-- Fine lower semicontinuous regularization is pointwise bounded above by the original function. -/
theorem fineLscRegularization_le {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) : fineLscRegularization W f ≤ f :=
  @lscRegularization_le X (fineTopology W) f

/-- Fine lower semicontinuous regularization is monotone. -/
theorem fineLscRegularization_mono {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    {f g : X → ℝ≥0∞} (h : f ≤ g) :
    fineLscRegularization W f ≤ fineLscRegularization W g :=
  @lscRegularization_mono X (fineTopology W) f g h

end FineTopology

/-! ### Réduite and Balayage -/

section Reduite

/-- The réduite $R_f^A(x) = \inf \{v(x) : v \in W,\ \forall z \in A,\ f(z) \le v(z)\}$ of a
function $f : X \to [0, \infty]$ on a set $A \subseteq X$ with respect to a cone $W$. -/
@[expose]
noncomputable def reduite {X : Type*} (W : Set (X → ℝ≥0∞)) (f : X → ℝ≥0∞) (A : Set X) :
    X → ℝ≥0∞ :=
  fun x ↦ ⨅ (v ∈ W) (_ : ∀ z ∈ A, f z ≤ v z), v x

/-- Unfolding identity for `reduite`. -/
lemma reduite_def {X : Type*} (W : Set (X → ℝ≥0∞)) (f : X → ℝ≥0∞) (A : Set X) :
    reduite W f A = fun x ↦ ⨅ (v ∈ W) (_ : ∀ z ∈ A, f z ≤ v z), v x := rfl

@[simp, grind =]
lemma reduite_apply {X : Type*} (W : Set (X → ℝ≥0∞)) (f : X → ℝ≥0∞) (A : Set X) (x : X) :
    reduite W f A x = ⨅ (v ∈ W) (_ : ∀ z ∈ A, f z ≤ v z), v x := rfl

/-- The balayage $\widehat{R}_f^A$ of $f : X \to [0, \infty]$ on $A \subseteq X$, defined as the
lower semicontinuous regularization of `reduite W f A`. -/
@[expose]
noncomputable def balayage {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) (A : Set X) : X → ℝ≥0∞ :=
  lscRegularization (reduite W f A)

/-- Unfolding identity for `balayage`. -/
lemma balayage_def {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) (A : Set X) :
    balayage W f A = lscRegularization (reduite W f A) := rfl

@[simp, grind =]
lemma balayage_apply {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) (A : Set X) (x : X) :
    balayage W f A x = Filter.liminf (reduite W f A) (𝓝 x) := rfl

/-- The balayage $\widehat{R}_f^A$ is lower semicontinuous on $X$. -/
theorem lowerSemicontinuous_balayage {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) (A : Set X) : LowerSemicontinuous (balayage W f A) :=
  lowerSemicontinuous_lscRegularization (reduite W f A)

/-- The balayage $\widehat{R}_f^A$ is pointwise bounded above by the réduite $R_f^A$. -/
theorem balayage_le_reduite {X : Type*} [TopologicalSpace X] (W : Set (X → ℝ≥0∞))
    (f : X → ℝ≥0∞) (A : Set X) : balayage W f A ≤ reduite W f A :=
  lscRegularization_le (reduite W f A)

/-- Any $v \in W$ majorizing $f$ on $A$ dominates `reduite W f A` everywhere on $X$. -/
theorem reduite_le_of_mem {X : Type*} {W : Set (X → ℝ≥0∞)} {f v : X → ℝ≥0∞} {A : Set X}
    (hv : v ∈ W) (hle : ∀ z ∈ A, f z ≤ v z) : reduite W f A ≤ v := by
  intro x
  rw [reduite_apply]
  exact iInf₂_le_of_le v hv (iInf_le (fun _ : ∀ z ∈ A, f z ≤ v z ↦ v x) hle)

/-- For every $u \in W$ and $A \subseteq X$, `reduite W u A` is bounded above by $u$. -/
theorem reduite_le_self_of_mem {X : Type*} {W : Set (X → ℝ≥0∞)} {u : X → ℝ≥0∞} (hu : u ∈ W)
    (A : Set X) : reduite W u A ≤ u :=
  reduite_le_of_mem hu fun _ _ ↦ le_rfl

/-- For every $u \in W$ and $x \in A$, `reduite W u A x = u x`. -/
theorem reduite_eq_self_on {X : Type*} {W : Set (X → ℝ≥0∞)} {u : X → ℝ≥0∞} (hu : u ∈ W)
    {A : Set X} {x : X} (hx : x ∈ A) : reduite W u A x = u x :=
  le_antisymm (reduite_le_self_of_mem hu A x) <|
    le_iInf₂ fun _ _ ↦ le_iInf fun hvA ↦ hvA x hx

/-- `reduite W f A` depends on $f$ only through its restriction to $A$. -/
theorem reduite_congr_on {X : Type*} (W : Set (X → ℝ≥0∞)) {f g : X → ℝ≥0∞} {A : Set X}
    (h : EqOn f g A) : reduite W f A = reduite W g A := by
  refine le_antisymm ?_ ?_
  · exact fun x ↦ le_iInf₂ fun v hv ↦ le_iInf fun hvA ↦
      reduite_le_of_mem (v := v) hv (fun z hz ↦ (h hz).trans_le (hvA z hz)) x
  · exact fun x ↦ le_iInf₂ fun v hv ↦ le_iInf fun hvA ↦
      reduite_le_of_mem (v := v) hv (fun z hz ↦ (h hz).symm.trans_le (hvA z hz)) x

/-- Monotonicity of `reduite W f A` in the function argument $f$. -/
theorem reduite_mono_fun {X : Type*} {W : Set (X → ℝ≥0∞)} {f g : X → ℝ≥0∞} (hfg : f ≤ g)
    (A : Set X) : reduite W f A ≤ reduite W g A :=
  fun x ↦ le_iInf₂ fun v hv ↦ le_iInf fun hvA ↦
    reduite_le_of_mem (v := v) hv (fun z hz ↦ (hfg z).trans (hvA z hz)) x

/-- Monotonicity of `reduite W f A` in the set argument $A$. -/
theorem reduite_mono_set {X : Type*} {W : Set (X → ℝ≥0∞)} {A B : Set X} (hAB : A ⊆ B)
    (f : X → ℝ≥0∞) : reduite W f A ≤ reduite W f B :=
  fun x ↦ le_iInf₂ fun v hv ↦ le_iInf fun hvB ↦
    reduite_le_of_mem (v := v) hv (fun z hz ↦ hvB z (hAB hz)) x

/-- If $0 \in W$, the réduite of $0$ on any set $A$ vanishes identically. -/
theorem reduite_zero {X : Type*} {W : Set (X → ℝ≥0∞)} (h0 : (0 : X → ℝ≥0∞) ∈ W) (A : Set X) :
    reduite W 0 A = 0 :=
  le_bot_iff.mp (reduite_le_self_of_mem h0 A)

/-- If $0 \in W$, the réduite of any function on the empty set vanishes identically. -/
theorem reduite_empty {X : Type*} {W : Set (X → ℝ≥0∞)} (h0 : (0 : X → ℝ≥0∞) ∈ W)
    (f : X → ℝ≥0∞) : reduite W f ∅ = 0 :=
  le_bot_iff.mp (reduite_le_of_mem h0 fun _ hz ↦ hz.elim)

private lemma smul_reduite_le_of_ne_zero {X : Type*} {W : Set (X → ℝ≥0∞)}
    (hsmul : ∀ (c : ℝ≥0) {u}, u ∈ W → c • u ∈ W) {c : ℝ≥0} (hc : c ≠ 0) (f : X → ℝ≥0∞)
    (A : Set X) : c • reduite W f A ≤ reduite W (c • f) A := by
  intro x
  rw [Pi.smul_apply, reduite_apply]
  refine le_iInf₂ fun v hv ↦ le_iInf fun hvA ↦ ?_
  have hmem : c⁻¹ • v ∈ W := hsmul c⁻¹ hv
  have hdom : ∀ z ∈ A, f z ≤ (c⁻¹ • v) z := by
    intro z hz
    calc
      f z = (c⁻¹ * c) • f z := by rw [inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • (c • f) z := mul_smul c⁻¹ c (f z)
      _ ≤ (c⁻¹ • v) z := smul_le_smul_of_nonneg_left (hvA z hz) zero_le
  calc
    c • reduite W f A x ≤ c • (c⁻¹ • v) x :=
      smul_le_smul_of_nonneg_left (reduite_le_of_mem hmem hdom x) zero_le
    _ = (c * c⁻¹) • v x := (mul_smul c c⁻¹ (v x)).symm
    _ = v x := by rw [mul_inv_cancel₀ hc, one_smul]

/-- Nonnegative real scalar homogeneity of `reduite` when $0 \in W$ and $W$ is closed under
`ℝ≥0`-scalar multiplication. -/
theorem reduite_smul {X : Type*} {W : Set (X → ℝ≥0∞)} (h0 : (0 : X → ℝ≥0∞) ∈ W)
    (hsmul : ∀ (c : ℝ≥0) {u}, u ∈ W → c • u ∈ W) (c : ℝ≥0) (f : X → ℝ≥0∞) (A : Set X) :
    reduite W (c • f) A = c • reduite W f A := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [reduite_zero h0 A]
  · refine le_antisymm ?_ (smul_reduite_le_of_ne_zero hsmul hc f A)
    have hinv : c⁻¹ • reduite W (c • f) A ≤ reduite W f A := by
      have hraw := smul_reduite_le_of_ne_zero hsmul (inv_ne_zero hc) (c • f) A
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hraw
    calc
      reduite W (c • f) A = (c * c⁻¹) • reduite W (c • f) A := by
        rw [mul_inv_cancel₀ hc, one_smul]
      _ = c • (c⁻¹ • reduite W (c • f) A) := mul_smul c c⁻¹ _
      _ ≤ c • reduite W f A := fun x ↦ by
        simp only [Pi.smul_apply]
        exact smul_le_smul_of_nonneg_left (hinv x) zero_le

/-- Subadditivity of `reduite` when $W$ is closed under pointwise addition. -/
theorem reduite_add_le {X : Type*} {W : Set (X → ℝ≥0∞)}
    (hadd : ∀ {u v}, u ∈ W → v ∈ W → u + v ∈ W) (f g : X → ℝ≥0∞) (A : Set X) :
    reduite W (f + g) A ≤ reduite W f A + reduite W g A := by
  intro x
  rw [Pi.add_apply, reduite_apply (W := W) f, reduite_apply (W := W) g, ENNReal.iInf_add]
  refine le_iInf fun u ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hu ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun huA ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun v ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hv ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hvA ↦ ?_
  exact reduite_le_of_mem (v := u + v) (hadd hu hv)
    (fun z hz ↦ add_le_add (huA z hz) (hvA z hz)) x

end Reduite

/-! ### Continuous Real Potentials and General Potentials -/

section Potentials

variable {X : Type*} [TopologicalSpace X]

/-- A function $p : X \to [0, \infty]$ is a *continuous real potential* with respect to $W$ if
$p \in W$ is continuous and everywhere finite, and admits a continuous strictly positive finite
function $q \in W$ dominating $p$ at infinity ($\forall \varepsilon > 0$, $p \le \varepsilon q$
outside some compact set $K \subseteq X$). -/
@[expose]
def IsContinuousPotential (W : Set (X → ℝ≥0∞)) (p : X → ℝ≥0∞) : Prop :=
  p ∈ W ∧ Continuous p ∧ (∀ x, p x < ⊤) ∧
    ∃ q ∈ W, Continuous q ∧ (∀ x, 0 < q x ∧ q x < ⊤) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ z ∈ Kᶜ, p z ≤ (ε : ℝ≥0∞) * q z

/-- Unfolding identity for `IsContinuousPotential`. -/
lemma isContinuousPotential_def (W : Set (X → ℝ≥0∞)) (p : X → ℝ≥0∞) :
    IsContinuousPotential W p ↔
      p ∈ W ∧ Continuous p ∧ (∀ x, p x < ⊤) ∧
        ∃ q ∈ W, Continuous q ∧ (∀ x, 0 < q x ∧ q x < ⊤) ∧
          ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ z ∈ Kᶜ, p z ≤ (ε : ℝ≥0∞) * q z :=
  Iff.rfl

/-- Every continuous real potential belongs to $W$. -/
lemma IsContinuousPotential.mem {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsContinuousPotential W p) : p ∈ W := hp.1

/-- Every continuous real potential is continuous on $X$. -/
lemma IsContinuousPotential.continuous {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsContinuousPotential W p) : Continuous p := hp.2.1

/-- Every continuous real potential takes finite values everywhere on $X$. -/
lemma IsContinuousPotential.lt_top {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsContinuousPotential W p) (x : X) : p x < ⊤ := hp.2.2.1 x

/-- Every continuous real potential is nowhere equal to $\infty$. -/
lemma IsContinuousPotential.ne_top {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsContinuousPotential W p) (x : X) : p x ≠ ⊤ := (hp.lt_top x).ne

/-- Extracting a strictly positive continuous finite dominating element $q \in W$ for a continuous
real potential $p$. -/
lemma IsContinuousPotential.exists_dominating {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsContinuousPotential W p) :
    ∃ q ∈ W, Continuous q ∧ (∀ x, 0 < q x ∧ q x < ⊤) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ z ∈ Kᶜ, p z ≤ (ε : ℝ≥0∞) * q z :=
  hp.2.2.2

/-- The set $\mathcal{P}(X)$ of continuous real potentials associated with $W$. -/
@[expose]
def continuousPotentials (W : Set (X → ℝ≥0∞)) : Set (X → ℝ≥0∞) :=
  {p | IsContinuousPotential W p}

/-- Unfolding identity for `continuousPotentials`. -/
lemma continuousPotentials_def (W : Set (X → ℝ≥0∞)) :
    continuousPotentials W = {p | IsContinuousPotential W p} := rfl

@[simp, grind =]
lemma mem_continuousPotentials_iff {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞} :
    p ∈ continuousPotentials W ↔ IsContinuousPotential W p := Iff.rfl

/-- Every element of `continuousPotentials W` belongs to $W$. -/
theorem continuousPotentials_subset (W : Set (X → ℝ≥0∞)) : continuousPotentials W ⊆ W :=
  fun _ hp ↦ hp.mem

/-- A function $p : X \to [0, \infty]$ is a *potential* with respect to $W$ if $p \in W$ is finite
on a dense subset of $X$ and $\inf_{K \text{ compact}} R_p^{K^c}(x) = 0$ for every $x \in X$. -/
@[expose]
def IsPotential (W : Set (X → ℝ≥0∞)) (p : X → ℝ≥0∞) : Prop :=
  p ∈ W ∧ Dense {x | p x < ⊤} ∧
    ∀ x : X, (⨅ (K : Set X) (_ : IsCompact K), reduite W p Kᶜ x) = 0

/-- Unfolding identity for `IsPotential`. -/
lemma isPotential_def (W : Set (X → ℝ≥0∞)) (p : X → ℝ≥0∞) :
    IsPotential W p ↔
      p ∈ W ∧ Dense {x | p x < ⊤} ∧
        ∀ x : X, (⨅ (K : Set X) (_ : IsCompact K), reduite W p Kᶜ x) = 0 := Iff.rfl

@[grind =]
lemma isPotential_iff {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞} :
    IsPotential W p ↔
      p ∈ W ∧ Dense {x | p x < ⊤} ∧
        ∀ x : X, (⨅ (K : Set X) (_ : IsCompact K), reduite W p Kᶜ x) = 0 := Iff.rfl

/-- Every potential belongs to $W$. -/
lemma IsPotential.mem {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞} (hp : IsPotential W p) : p ∈ W :=
  hp.1

/-- Every potential is finite on a dense subset of $X$. -/
lemma IsPotential.dense_lt_top {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞} (hp : IsPotential W p) :
    Dense {x | p x < ⊤} := hp.2.1

/-- Vanishing of the infimum of exterior réduites for a potential. -/
lemma IsPotential.iInf_reduite_compl_eq_zero {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsPotential W p) (x : X) :
    (⨅ (K : Set X) (_ : IsCompact K), reduite W p Kᶜ x) = 0 := hp.2.2 x

private lemma eq_zero_of_forall_nnreal_pos_le {a : ℝ≥0∞}
    (h : ∀ δ : ℝ≥0, 0 < δ → a ≤ (δ : ℝ≥0∞)) : a = 0 := by
  by_contra ha
  have hpos : 0 < a := pos_iff_ne_zero.mpr ha
  obtain ⟨b, hb0, hba⟩ := exists_between hpos
  let δ : ℝ≥0 := (b ⊓ 1).toNNReal
  have hδ_lt_top : b ⊓ 1 < ⊤ := lt_of_le_of_lt inf_le_right ENNReal.one_lt_top
  have hδ_coe : (δ : ℝ≥0∞) = b ⊓ 1 := ENNReal.coe_toNNReal hδ_lt_top.ne
  have hδ_pos : 0 < δ := by
    rw [← ENNReal.coe_pos, hδ_coe]
    exact lt_inf_iff.mpr ⟨hb0, zero_lt_one⟩
  exact (lt_of_le_of_lt inf_le_left hba).not_ge (hδ_coe ▸ h δ hδ_pos)

/-- When $W$ is closed under `ℝ≥0`-scalar multiplication, every continuous real potential is a
potential. -/
theorem IsContinuousPotential.isPotential {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsContinuousPotential W p) (hsmul : ∀ (c : ℝ≥0) {u}, u ∈ W → c • u ∈ W) :
    IsPotential W p := by
  refine ⟨hp.mem, ?_, ?_⟩
  · have huniv : {x : X | p x < ⊤} = univ := eq_univ_of_forall fun x ↦ hp.lt_top x
    rw [huniv]
    exact dense_univ
  · intro x
    obtain ⟨q, hqW, _, hq_pos_fin, hq_dom⟩ := hp.exists_dominating
    have hqx_pos : 0 < q x := (hq_pos_fin x).1
    have hqx_ne_top : q x ≠ ⊤ := (hq_pos_fin x).2.ne
    let qx : ℝ≥0 := (q x).toNNReal
    have hqx_coe : (qx : ℝ≥0∞) = q x := ENNReal.coe_toNNReal hqx_ne_top
    have hqx_nnpos : 0 < qx := by
      rw [← ENNReal.coe_pos, hqx_coe]
      exact hqx_pos
    refine eq_zero_of_forall_nnreal_pos_le fun δ hδ ↦ ?_
    obtain ⟨K, hK, hKdom⟩ := hq_dom (δ / qx) (div_pos hδ hqx_nnpos)
    have hmem : (δ / qx) • q ∈ W := hsmul (δ / qx) hqW
    have hle : reduite W p Kᶜ x ≤ ((δ / qx) • q) x :=
      reduite_le_of_mem hmem hKdom x
    refine (iInf₂_le K hK).trans (hle.trans ?_)
    rw [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ← hqx_coe, ← ENNReal.coe_mul,
      div_mul_cancel₀ δ hqx_nnpos.ne']

end Potentials

/-! ### Bliedtner–Hansen Balayage Spaces -/

/-- A *Bliedtner–Hansen balayage space* on a topological space $X$ is a convex cone
$W \subseteq (X \to [0, \infty])$ of lower semicontinuous functions closed under upward-directed
suprema, lower semicontinuous regularizations of nonempty infima (agreeing with fine lower
semicontinuous regularizations), Riesz decomposition, and sequential approximation, linear point
separation, and strict positivity of `continuousPotentials W`. -/
class IsBalayageSpace (X : Type*) [TopologicalSpace X] (W : Set (X → ℝ≥0∞)) : Prop where
  /-- Every hyperharmonic function $u \in W$ is lower semicontinuous on $X$. -/
  lowerSemicontinuous_mem : ∀ {u}, u ∈ W → LowerSemicontinuous u
  /-- The zero function belongs to $W$. -/
  zero_mem : 0 ∈ W
  /-- $W$ is closed under pointwise addition. -/
  add_mem : ∀ {u v}, u ∈ W → v ∈ W → u + v ∈ W
  /-- $W$ is closed under scalar multiplication by nonnegative real numbers. -/
  smul_mem : ∀ (c : ℝ≥0) {u}, u ∈ W → c • u ∈ W
  /-- Axiom $(B_1)$: $W$ is closed under suprema of nonempty upward-directed subsets. -/
  sSup_mem : ∀ {F}, F ⊆ W → F.Nonempty → DirectedOn (· ≤ ·) F → sSup F ∈ W
  /-- Axiom $(B_2)$, part 1: the lower semicontinuous regularization of the infimum of any nonempty
  subset of $W$ belongs to $W$. -/
  lscRegularization_sInf_mem : ∀ {V}, V ⊆ W → V.Nonempty → lscRegularization (sInf V) ∈ W
  /-- Axiom $(B_2)$, part 2: for any nonempty subset $V \subseteq W$, the fine lower semicontinuous
  regularization of $\inf V$ agrees with the ambient lower semicontinuous regularization. -/
  fineLscRegularization_sInf_eq :
    ∀ {V}, V ⊆ W → V.Nonempty → fineLscRegularization W (sInf V) = lscRegularization (sInf V)
  /-- Axiom $(B_3)$: Riesz decomposition property in $W$. -/
  riesz_decomposition :
    ∀ {u v₁ v₂}, u ∈ W → v₁ ∈ W → v₂ ∈ W → u ≤ v₁ + v₂ →
      ∃ u₁ ∈ W, ∃ u₂ ∈ W, u = u₁ + u₂ ∧ u₁ ≤ v₁ ∧ u₂ ≤ v₂
  /-- Axiom $(B_4)$(i): every $u \in W$ is the pointwise supremum of a nondecreasing sequence of
  continuous real potentials. -/
  exists_monotone_continuousPotential_iSup :
    ∀ {u}, u ∈ W → ∃ p : ℕ → X → ℝ≥0∞,
      (∀ k, p k ∈ continuousPotentials W) ∧ Monotone p ∧ (⨆ k, p k) = u
  /-- Axiom $(B_4)$(ii): `continuousPotentials W` separates distinct points of $X$ linearly. -/
  separates_continuousPotentials :
    ∀ ⦃x y : X⦄, x ≠ y →
      ∃ p ∈ continuousPotentials W, ∃ q ∈ continuousPotentials W, p x * q y ≠ p y * q x
  /-- Axiom $(B_4)$(iii): at every point of $X$ some continuous real potential is strictly
  positive. -/
  exists_pos_continuousPotential : ∀ x : X, ∃ p ∈ continuousPotentials W, 0 < p x

section BalayageSpaceLemmas

variable {X : Type*} [TopologicalSpace X] {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]

/-- In a balayage space, $W$ is closed under suprema of monotone families indexed by a nonempty
directed preorder (in particular, monotone sequences indexed by `ℕ`). -/
theorem IsBalayageSpace.iSup_mem_of_monotone {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] {u : ι → X → ℝ≥0∞} (hu : ∀ i, u i ∈ W) (hmono : Monotone u) :
    (⨆ i, u i) ∈ W := by
  rw [← sSup_range]
  exact IsBalayageSpace.sSup_mem (range_subset_iff.mpr hu) (range_nonempty u)
    (directedOn_range.mpr hmono.directed_le)

/-- In a balayage space, $W$ is closed under binary pointwise minima $u \sqcap v$. -/
theorem IsBalayageSpace.inf_mem {u v : X → ℝ≥0∞} (hu : u ∈ W) (hv : v ∈ W) : u ⊓ v ∈ W := by
  have hmem : lscRegularization (sInf ({u, v} : Set (X → ℝ≥0∞))) ∈ W :=
    IsBalayageSpace.lscRegularization_sInf_mem
      (pair_subset hu hv) (insert_nonempty u {v})
  rwa [sInf_pair, lscRegularization_inf_of_lowerSemicontinuous
    (IsBalayageSpace.lowerSemicontinuous_mem hu)
    (IsBalayageSpace.lowerSemicontinuous_mem hv)] at hmem

/-- For every $u \in W$ and $A \subseteq X$, the balayage $\widehat{R}_u^A$ belongs to $W$. -/
theorem balayage_mem_of_mem {u : X → ℝ≥0∞} (hu : u ∈ W) (A : Set X) :
    balayage W u A ∈ W := by
  let V : Set (X → ℝ≥0∞) := {v | v ∈ W ∧ ∀ z ∈ A, u z ≤ v z}
  have hVW : V ⊆ W := fun _ hv ↦ hv.1
  have hVne : V.Nonempty := ⟨u, hu, fun _ _ ↦ le_rfl⟩
  have hsInf : sInf V = reduite W u A := by
    ext x
    rw [sInf_apply, iInf_subtype, reduite_apply]
    simp only [V, Set.mem_ofPred_eq, iInf_and]
  rw [balayage_def, ← hsInf]
  exact IsBalayageSpace.lscRegularization_sInf_mem hVW hVne

/-- In a balayage space, the réduite of $0$ on any set $A$ vanishes identically. -/
@[simp, grind =]
theorem IsBalayageSpace.reduite_zero (A : Set X) : reduite W 0 A = 0 :=
  PaperLib.MeasureTheory.reduite_zero IsBalayageSpace.zero_mem A

/-- In a balayage space, the réduite of any function on $\emptyset$ vanishes identically. -/
@[simp, grind =]
theorem IsBalayageSpace.reduite_empty (f : X → ℝ≥0∞) : reduite W f ∅ = 0 :=
  PaperLib.MeasureTheory.reduite_empty IsBalayageSpace.zero_mem f

/-- In a balayage space, `reduite` is homogeneous under `ℝ≥0`-scalar multiplication. -/
theorem IsBalayageSpace.reduite_smul (c : ℝ≥0) (f : X → ℝ≥0∞) (A : Set X) :
    reduite W (c • f) A = c • reduite W f A :=
  PaperLib.MeasureTheory.reduite_smul IsBalayageSpace.zero_mem IsBalayageSpace.smul_mem c f A

/-- In a balayage space, `reduite` is subadditive on arbitrary functions $X \to [0, \infty]$. -/
theorem IsBalayageSpace.reduite_add_le (f g : X → ℝ≥0∞) (A : Set X) :
    reduite W (f + g) A ≤ reduite W f A + reduite W g A :=
  PaperLib.MeasureTheory.reduite_add_le IsBalayageSpace.add_mem f g A

/-- The zero function is a continuous real potential in any balayage space. -/
theorem zero_mem_continuousPotentials : (0 : X → ℝ≥0∞) ∈ continuousPotentials W := by
  rw [mem_continuousPotentials_iff]
  refine ⟨IsBalayageSpace.zero_mem, continuous_const, fun _ ↦ ENNReal.zero_lt_top, ?_⟩
  rcases isEmpty_or_nonempty X with hE | hne
  · exact ⟨0, IsBalayageSpace.zero_mem, continuous_const, fun x ↦ hE.elim x,
      fun _ _ ↦ ⟨∅, isCompact_empty, fun _ _ ↦ zero_le⟩⟩
  · obtain ⟨x₀⟩ := hne
    obtain ⟨p₀, hp₀, _⟩ := IsBalayageSpace.exists_pos_continuousPotential (W := W) x₀
    obtain ⟨q, hqW, hq_cont, hq_pos, _⟩ := hp₀.exists_dominating
    exact ⟨q, hqW, hq_cont, hq_pos, fun _ _ ↦ ⟨∅, isCompact_empty, fun _ _ ↦ zero_le⟩⟩

/-- `continuousPotentials W` is closed under pointwise addition in a balayage space. -/
theorem add_mem_continuousPotentials {p₁ p₂ : X → ℝ≥0∞} (hp₁ : p₁ ∈ continuousPotentials W)
    (hp₂ : p₂ ∈ continuousPotentials W) : p₁ + p₂ ∈ continuousPotentials W := by
  rw [mem_continuousPotentials_iff] at hp₁ hp₂ ⊢
  obtain ⟨q₁, hq₁W, hq₁_cont, hq₁_pos, hq₁_dom⟩ := hp₁.exists_dominating
  obtain ⟨q₂, hq₂W, hq₂_cont, hq₂_pos, hq₂_dom⟩ := hp₂.exists_dominating
  refine ⟨IsBalayageSpace.add_mem hp₁.mem hp₂.mem, hp₁.continuous.add hp₂.continuous,
    fun x ↦ ENNReal.add_lt_top.mpr ⟨hp₁.lt_top x, hp₂.lt_top x⟩,
    q₁ + q₂, IsBalayageSpace.add_mem hq₁W hq₂W, hq₁_cont.add hq₂_cont, ?_, ?_⟩
  · intro x
    exact ⟨add_pos_of_pos_of_nonneg (hq₁_pos x).1 zero_le,
      ENNReal.add_lt_top.mpr ⟨(hq₁_pos x).2, (hq₂_pos x).2⟩⟩
  · intro ε hε
    obtain ⟨K₁, hK₁, hdom₁⟩ := hq₁_dom ε hε
    obtain ⟨K₂, hK₂, hdom₂⟩ := hq₂_dom ε hε
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun z hz ↦ ?_⟩
    rw [compl_union] at hz
    calc
      (p₁ + p₂) z = p₁ z + p₂ z := rfl
      _ ≤ (ε : ℝ≥0∞) * q₁ z + (ε : ℝ≥0∞) * q₂ z := add_le_add (hdom₁ z hz.1) (hdom₂ z hz.2)
      _ = (ε : ℝ≥0∞) * (q₁ + q₂) z := (mul_add (ε : ℝ≥0∞) (q₁ z) (q₂ z)).symm

/-- `continuousPotentials W` is closed under `ℝ≥0`-scalar multiplication in a balayage space. -/
theorem smul_mem_continuousPotentials (c : ℝ≥0) {p : X → ℝ≥0∞}
    (hp : p ∈ continuousPotentials W) : c • p ∈ continuousPotentials W := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using zero_mem_continuousPotentials (X := X) (W := W)
  · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc
    rw [mem_continuousPotentials_iff] at hp ⊢
    obtain ⟨q, hqW, hq_cont, hq_pos, hq_dom⟩ := hp.exists_dominating
    refine ⟨IsBalayageSpace.smul_mem c hp.mem, hp.continuous.const_smul c,
      fun x ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (hp.lt_top x),
      q, hqW, hq_cont, hq_pos, fun ε hε ↦ ?_⟩
    obtain ⟨K, hK, hdom⟩ := hq_dom (ε / c) (div_pos hε hc_pos)
    refine ⟨K, hK, fun z hz ↦ ?_⟩
    calc
      (c • p) z = (c : ℝ≥0∞) * p z := rfl
      _ ≤ (c : ℝ≥0∞) * (((ε / c : ℝ≥0) : ℝ≥0∞) * q z) :=
        mul_le_mul_of_nonneg_left (hdom z hz) zero_le
      _ = ((c * (ε / c) : ℝ≥0) : ℝ≥0∞) * q z := by rw [ENNReal.coe_mul, mul_assoc]
      _ = (ε : ℝ≥0∞) * q z := by rw [mul_div_cancel₀ ε hc]

/-- `continuousPotentials W` is closed under binary pointwise minima $p_1 \sqcap p_2$ in a
balayage space. -/
theorem inf_mem_continuousPotentials {p₁ p₂ : X → ℝ≥0∞} (hp₁ : p₁ ∈ continuousPotentials W)
    (hp₂ : p₂ ∈ continuousPotentials W) : p₁ ⊓ p₂ ∈ continuousPotentials W := by
  rw [mem_continuousPotentials_iff] at hp₁ hp₂ ⊢
  obtain ⟨q₁, hq₁W, hq₁_cont, hq₁_pos, hq₁_dom⟩ := hp₁.exists_dominating
  refine ⟨IsBalayageSpace.inf_mem hp₁.mem hp₂.mem, hp₁.continuous.inf hp₂.continuous,
    fun x ↦ lt_of_le_of_lt inf_le_left (hp₁.lt_top x),
    q₁, hq₁W, hq₁_cont, hq₁_pos, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hdom⟩ := hq₁_dom ε hε
  exact ⟨K, hK, fun z hz ↦ inf_le_left.trans (hdom z hz)⟩

/-- Every element of `continuousPotentials W` is a potential in a balayage space. -/
theorem isPotential_of_mem_continuousPotentials {p : X → ℝ≥0∞}
    (hp : p ∈ continuousPotentials W) : IsPotential W p :=
  hp.isPotential IsBalayageSpace.smul_mem

/-- Exact additivity of `reduite` on cone elements $u_1, u_2 \in W$ that are finite on $A$, proved
via `IsBalayageSpace.inf_mem` and Riesz decomposition. -/
theorem reduite_add_of_mem_of_lt_top {u₁ u₂ : X → ℝ≥0∞} (hu₁ : u₁ ∈ W) (hu₂ : u₂ ∈ W)
    {A : Set X} (hfin₁ : ∀ z ∈ A, u₁ z < ⊤) (hfin₂ : ∀ z ∈ A, u₂ z < ⊤) :
    reduite W (u₁ + u₂) A = reduite W u₁ A + reduite W u₂ A := by
  refine le_antisymm (reduite_add_le IsBalayageSpace.add_mem u₁ u₂ A) fun x ↦ ?_
  rw [Pi.add_apply, reduite_apply]
  refine le_iInf₂ fun v hv ↦ le_iInf fun hvA ↦ ?_
  have hw_mem : (u₁ + u₂) ⊓ v ∈ W :=
    IsBalayageSpace.inf_mem (IsBalayageSpace.add_mem hu₁ hu₂) hv
  obtain ⟨w₁, hw₁W, w₂, hw₂W, hw_eq, hw₁_le, hw₂_le⟩ :=
    IsBalayageSpace.riesz_decomposition hw_mem hu₁ hu₂ inf_le_left
  have hsum_eq_on : ∀ z ∈ A, w₁ z + w₂ z = u₁ z + u₂ z := by
    intro z hz
    have hz_eq := congr_fun hw_eq z
    change min (u₁ z + u₂ z) (v z) = w₁ z + w₂ z at hz_eq
    rw [min_eq_left (show u₁ z + u₂ z ≤ v z from hvA z hz)] at hz_eq
    exact hz_eq.symm
  have hw₁_on : ∀ z ∈ A, u₁ z ≤ w₁ z := by
    intro z hz
    have hle : u₁ z + u₂ z ≤ w₁ z + u₂ z := by
      rw [← hsum_eq_on z hz]
      exact add_le_add_right (hw₂_le z) (w₁ z)
    exact (ENNReal.add_le_add_iff_right (hfin₂ z hz).ne).mp hle
  have hw₂_on : ∀ z ∈ A, u₂ z ≤ w₂ z := by
    intro z hz
    have hle : u₁ z + u₂ z ≤ u₁ z + w₂ z := by
      rw [← hsum_eq_on z hz]
      exact add_le_add_left (hw₁_le z) (w₂ z)
    exact (ENNReal.add_le_add_iff_left (hfin₁ z hz).ne).mp hle
  calc
    reduite W u₁ A x + reduite W u₂ A x ≤ w₁ x + w₂ x :=
      add_le_add (reduite_le_of_mem hw₁W hw₁_on x) (reduite_le_of_mem hw₂W hw₂_on x)
    _ = ((u₁ + u₂) ⊓ v) x := (congr_fun hw_eq x).symm
    _ ≤ v x := inf_le_right

/-- Exact additivity of `reduite` on `continuousPotentials W` in a balayage space:
$R_{p_1 + p_2}^A = R_{p_1}^A + R_{p_2}^A$ for all $p_1, p_2 \in \mathcal{P}(X)$ and $A \subseteq X$.
-/
theorem reduite_add_continuousPotentials {p₁ p₂ : X → ℝ≥0∞} (hp₁ : p₁ ∈ continuousPotentials W)
    (hp₂ : p₂ ∈ continuousPotentials W) (A : Set X) :
    reduite W (p₁ + p₂) A = reduite W p₁ A + reduite W p₂ A :=
  reduite_add_of_mem_of_lt_top hp₁.mem hp₂.mem
    (fun z _ ↦ hp₁.lt_top z) (fun z _ ↦ hp₂.lt_top z)

end BalayageSpaceLemmas

/-! ### Fatou Lower Semicontinuity and Continuity of Nonnegative LSC Summands -/

section AnalyticHelpers

private lemma lowerSemicontinuous_mul_const {X : Type*} [TopologicalSpace X] {g : X → ℝ≥0∞}
    (hg : LowerSemicontinuous g) (c : ℝ≥0∞) :
    LowerSemicontinuous fun x ↦ g x * c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using lowerSemicontinuous_const
  · rcases eq_or_ne c ⊤ with rfl | hctop
    · intro x b hb
      have hgx : 0 < g x := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hb
      filter_upwards [hg x 0 hgx] with z hz
      exact hb.trans_le (by simp [ENNReal.mul_top hz.ne'])
    · exact (ENNReal.continuous_mul_const hctop).comp_lowerSemicontinuous hg
        fun _ _ h ↦ mul_le_mul_of_nonneg_right h zero_le

/-- Parametric Fatou lower semicontinuity: on a first-countable topological space $X$, if
$G : X \to Y \to [0, \infty]$ is measurable in its second variable for each $x \in X$ and lower
semicontinuous in its first variable for each $y \in Y$, then
$x \mapsto \int^- y, G(x, y)\,d\mu(y)$ is lower semicontinuous on $X$. -/
theorem lowerSemicontinuous_lintegral {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Y] {μ : Measure Y} {G : X → Y → ℝ≥0∞}
    (hGm : ∀ x, Measurable (G x)) (hGlsc : ∀ y, LowerSemicontinuous fun x ↦ G x y) :
    LowerSemicontinuous fun x ↦ ∫⁻ y, G x y ∂μ := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x
  calc
    ∫⁻ y, G x y ∂μ ≤ ∫⁻ y, lscRegularization (fun z ↦ G z y) x ∂μ :=
      lintegral_mono fun y ↦ (hGlsc y).le_liminf x
    _ = ∫⁻ y, Filter.liminf (fun z ↦ G z y) (𝓝 x) ∂μ := rfl
    _ ≤ Filter.liminf (fun z ↦ ∫⁻ y, G z y ∂μ) (𝓝 x) := lintegral_liminf_le hGm

/-- Fatou lower semicontinuity of a potential integral $x \mapsto \int^- y, G(x, y) f(y)\,d\mu(y)$
on a first-countable space $X$ for any measurable weight $f : Y \to [0, \infty]$ (allowing
$f(y) = \infty$). -/
theorem lowerSemicontinuous_lintegral_mul {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Y] {μ : Measure Y} {G : X → Y → ℝ≥0∞}
    {f : Y → ℝ≥0∞} (hGm : ∀ x, Measurable (G x))
    (hGlsc : ∀ y, LowerSemicontinuous fun x ↦ G x y) (hf : Measurable f) :
    LowerSemicontinuous fun x ↦ ∫⁻ y, G x y * f y ∂μ :=
  lowerSemicontinuous_lintegral (fun x ↦ (hGm x).mul hf)
    fun y ↦ lowerSemicontinuous_mul_const (hGlsc y) (f y)

private lemma lowerSemicontinuous_toReal_of_lt_top {X : Type*} [TopologicalSpace X]
    {u : X → ℝ≥0∞} (hu : LowerSemicontinuous u) (hfin : ∀ x, u x < ⊤) :
    LowerSemicontinuous fun x ↦ (u x).toReal := by
  intro x a ha
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun y ↦ ha0.trans_le ENNReal.toReal_nonneg
  · push Not at ha0
    have hlt : ENNReal.ofReal a < u x := by
      rw [← ENNReal.ofReal_toReal (hfin x).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).mpr ha
    filter_upwards [hu x (ENNReal.ofReal a) hlt] with y hy
    rw [← ENNReal.ofReal_toReal (hfin y).ne] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).mp hy

/-- If two lower semicontinuous functions $u, v : X \to [0, \infty]$ have everywhere finite sum and
their real-valued sum $x \mapsto (u(x) + v(x)).\mathrm{toReal}$ is continuous on $X$, then $u$, $v$,
$x \mapsto u(x).\mathrm{toReal}$, and $x \mapsto v(x).\mathrm{toReal}$ are all continuous on $X$. -/
theorem continuous_of_lowerSemicontinuous_add {X : Type*} [TopologicalSpace X]
    {u v : X → ℝ≥0∞} (hu : LowerSemicontinuous u) (hv : LowerSemicontinuous v)
    (hfin : ∀ x, u x + v x < ⊤) (hsum : Continuous fun x ↦ (u x + v x).toReal) :
    Continuous u ∧ Continuous v ∧
      Continuous (fun x ↦ (u x).toReal) ∧ Continuous (fun x ↦ (v x).toReal) := by
  have hu_lt : ∀ x, u x < ⊤ := fun x ↦ (ENNReal.add_lt_top.mp (hfin x)).1
  have hv_lt : ∀ x, v x < ⊤ := fun x ↦ (ENNReal.add_lt_top.mp (hfin x)).2
  have huR_lsc : LowerSemicontinuous fun x ↦ (u x).toReal :=
    lowerSemicontinuous_toReal_of_lt_top hu hu_lt
  have hvR_lsc : LowerSemicontinuous fun x ↦ (v x).toReal :=
    lowerSemicontinuous_toReal_of_lt_top hv hv_lt
  have hsum_eq : ∀ x, (u x + v x).toReal = (u x).toReal + (v x).toReal :=
    fun x ↦ ENNReal.toReal_add (hu_lt x).ne (hv_lt x).ne
  have huR_usc : UpperSemicontinuous fun x ↦ (u x).toReal := by
    intro x b hb
    change (u x).toReal < b at hb
    have hε : 0 < (b - (u x).toReal) / 2 := half_pos (sub_pos.mpr hb)
    have hs_ev : ∀ᶠ y in 𝓝 x, (u y + v y).toReal < (u x + v x).toReal + (b - (u x).toReal) / 2 :=
      hsum.continuousAt.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
    have hv_ev : ∀ᶠ y in 𝓝 x, (v x).toReal - (b - (u x).toReal) / 2 < (v y).toReal :=
      hvR_lsc x ((v x).toReal - (b - (u x).toReal) / 2) (sub_lt_self _ hε)
    filter_upwards [hs_ev, hv_ev] with y hsy hvy
    change (u y).toReal < b
    rw [hsum_eq y, hsum_eq x] at hsy
    linarith
  have huR_cont : Continuous fun x ↦ (u x).toReal :=
    continuous_iff_lower_upperSemicontinuous.mpr ⟨huR_lsc, huR_usc⟩
  have hvR_cont : Continuous fun x ↦ (v x).toReal := by
    have hv_eq : (fun x ↦ (v x).toReal) = fun x ↦ (u x + v x).toReal - (u x).toReal := by
      ext x
      rw [hsum_eq x, add_sub_cancel_left]
    rw [hv_eq]
    exact hsum.sub huR_cont
  have hu_cont : Continuous u := by
    have hu_eq : u = fun x ↦ ENNReal.ofReal (u x).toReal :=
      funext fun x ↦ (ENNReal.ofReal_toReal (hu_lt x).ne).symm
    rw [hu_eq]
    exact ENNReal.continuous_ofReal.comp huR_cont
  have hv_cont : Continuous v := by
    have hv_eq : v = fun x ↦ ENNReal.ofReal (v x).toReal :=
      funext fun x ↦ (ENNReal.ofReal_toReal (hv_lt x).ne).symm
    rw [hv_eq]
    exact ENNReal.continuous_ofReal.comp hvR_cont
  exact ⟨hu_cont, hv_cont, huR_cont, hvR_cont⟩

end AnalyticHelpers

end

end PaperLib.MeasureTheory
