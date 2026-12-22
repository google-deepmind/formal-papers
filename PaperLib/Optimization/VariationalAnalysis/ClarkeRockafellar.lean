module

public import PaperLib.Optimization.VariationalAnalysis.MetricSlope
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

/-!
# Clarke--Rockafellar Directional Derivatives, Subdifferentials, and F-Regularity

Clarke--Rockafellar generalized directional derivatives, subdifferentials, and Fr\'echet
regularity ($F$-regularity) for extended-real functionals on real normed spaces:

1. **Directional derivatives**: `epiFilter`, `ballInf`, `clarkeRockafellarEpsDirDeriv`,
   `clarkeRockafellarDirDeriv`, local Lipschitz coincidence
   `clarkeRockafellarDirDeriv_coe_eq_clarkeDirDeriv`, positive homogeneity
   `clarkeRockafellarDirDeriv_smul_right_of_pos`, and subadditivity
   `clarkeRockafellarDirDeriv_add_le` and `clarkeRockafellarDirDeriv_add_coe_le`.
2. **Subdifferentials and $F$-regularity**: `clarkeRockafellarSubdiff`, `effDomSubdiff`,
   `IsFrechetRegularAt`, `IsFrechetRegular`, locally Lipschitz and convex identifications,
   positive scaling, constant addition/subtraction, and translation invariance.

## Main declarations

- `VariationalAnalysis.epiFilter`, `VariationalAnalysis.ballInf`,
  `VariationalAnalysis.clarkeRockafellarEpsDirDeriv`,
  `VariationalAnalysis.clarkeRockafellarDirDeriv`,
  `VariationalAnalysis.clarkeRockafellarDirDeriv_coe_eq_clarkeDirDeriv`,
  `VariationalAnalysis.clarkeRockafellarDirDeriv_zero_right_le`,
  `VariationalAnalysis.clarkeRockafellarDirDeriv_smul_right_of_pos`,
  `VariationalAnalysis.clarkeRockafellarDirDeriv_add_le`,
  `VariationalAnalysis.clarkeRockafellarDirDeriv_add_coe_le`.
- `VariationalAnalysis.clarkeRockafellarSubdiff`,
  `VariationalAnalysis.effDomSubdiff`, `VariationalAnalysis.IsFrechetRegularAt`,
  `VariationalAnalysis.IsFrechetRegular`,
  `VariationalAnalysis.clarkeRockafellarSubdiff_coe_eq_clarkeSubdiff`,
  `VariationalAnalysis.clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn`,
  `VariationalAnalysis.clarkeRockafellarSubdiff_const_mul`,
  `VariationalAnalysis.clarkeRockafellarSubdiff_add_real_const`,
  `VariationalAnalysis.clarkeRockafellarSubdiff_sub_real_const`,
  `VariationalAnalysis.mem_clarkeRockafellarSubdiff_shift`,
  `VariationalAnalysis.frechetSubdiff_subset_clarkeRockafellarSubdiff`,
  `VariationalAnalysis.IsFrechetRegularAt.of_convexOn`,
  `VariationalAnalysis.IsFrechetRegular.of_convexOn`,
  `VariationalAnalysis.IsFrechetRegularAt.const_mul`,
  `VariationalAnalysis.IsFrechetRegularAt.add_real_const`,
  `VariationalAnalysis.IsFrechetRegularAt.sub_real_const`.

## References

* M. Ivanov, M. Konstantinov, N. Zlateva, *Subdifferential determination of a primal lower
  regular function on a Banach space*, arXiv:2502.13466 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace VariationalAnalysis

/-! ### Epigraphical Convergence Filter and Closed-Ball Infima -/

section EpigraphFilterAndBallInf

/-- The epigraphical convergence filter $y \to_f x$, defined as the comap of
$y \mapsto (y, f(y))$ along $\mathcal{N}(x, f(x))$ in $E \times \overline{\mathbb{R}}$. -/
noncomputable def epiFilter {E : Type*} [TopologicalSpace E] (f : E → EReal) (x : E) :
    Filter E :=
  Filter.comap (fun y ↦ (y, f y)) (𝓝 (x, f x))

/-- Definitional unfolding of `epiFilter`. -/
theorem epiFilter_def {E : Type*} [TopologicalSpace E] (f : E → EReal) (x : E) :
    epiFilter f x = Filter.comap (fun y ↦ (y, f y)) (𝓝 (x, f x)) := rfl

/-- The pure filter at $x$ is finer than `epiFilter f x`. -/
theorem pure_le_epiFilter {E : Type*} [TopologicalSpace E] (f : E → EReal) (x : E) :
    pure x ≤ epiFilter f x := by
  rw [epiFilter_def, ← Filter.map_le_iff_le_comap, Filter.map_pure]
  exact pure_le_nhds (x, f x)

/-- The epigraphical convergence filter `epiFilter f x` is nontrivial (`NeBot`). -/
instance neBot_epiFilter {E : Type*} [TopologicalSpace E] (f : E → EReal) (x : E) :
    (epiFilter f x).NeBot :=
  Filter.neBot_of_le (pure_le_epiFilter f x)

private lemma epiFilter_le_nhds {E : Type*} [TopologicalSpace E] (f : E → EReal) (x : E) :
    epiFilter f x ≤ 𝓝 x := continuous_fst.continuousAt.tendsto.comp tendsto_comap

private lemma tendsto_self_epiFilter {E : Type*} [TopologicalSpace E] (f : E → EReal) (x : E) :
    Tendsto f (epiFilter f x) (𝓝 (f x)) := continuous_snd.continuousAt.tendsto.comp tendsto_comap

private lemma epiFilter_eq_nhds_of_continuousAt {E : Type*} [TopologicalSpace E] {f : E → EReal}
    {x : E} (hf : ContinuousAt f x) : epiFilter f x = 𝓝 x :=
  le_antisymm (epiFilter_le_nhds f x) (tendsto_id.prodMk_nhds hf).le_comap

private lemma eventually_ne_bot_ne_top_epiFilter {E : Type*} [TopologicalSpace E] (f : E → EReal)
    {x : E} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    ∀ᶠ y in epiFilter f x, f y ≠ ⊥ ∧ f y ≠ ⊤ := by
  have h1 : (((f x).toReal - 1 : ℝ) : EReal) < f x := by
    conv_rhs => rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have h2 : f x < (((f x).toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  exact Filter.Eventually.mono (tendsto_self_epiFilter f x (IsOpen.mem_nhds isOpen_Ioo ⟨h1, h2⟩))
    fun _ hy ↦ ⟨ne_bot_of_gt hy.1, ne_top_of_lt hy.2⟩

private lemma epiFilter_fiber_eq {E : Type*} [TopologicalSpace E] {f g : E → EReal} {x : E}
    {φ ψ : E × EReal → EReal} (hφ : ContinuousAt φ (x, f x)) (hψ : ContinuousAt ψ (x, g x))
    (hfg : ∀ y, g y = φ (y, f y)) (hgf : ∀ y, f y = ψ (y, g y)) :
    epiFilter g x = epiFilter f x := by
  have hle : ∀ {u v : E → EReal} {χ : E × EReal → EReal},
      ContinuousAt χ (x, u x) → (∀ y, v y = χ (y, u y)) → epiFilter u x ≤ epiFilter v x := by
    intro u v χ hχ huv
    change Tendsto id (epiFilter u x) (epiFilter v x)
    rw [epiFilter_def, epiFilter_def, tendsto_comap_iff, show ((fun y ↦ (y, v y)) ∘ id) =
      (fun p : E × EReal ↦ (p.1, χ p)) ∘ fun y ↦ (y, u y) from
      funext fun y ↦ Prod.ext rfl (huv y)]
    exact (by simpa [huv x] using (continuousAt_fst.prodMk hχ).tendsto :
      Tendsto (fun p : E × EReal ↦ (p.1, χ p)) (𝓝 (x, u x)) (𝓝 (x, v x))).comp tendsto_comap
  exact le_antisymm (hle hψ hgf) (hle hφ hfg)

private lemma ereal_add_coe_sub_coe (s : EReal) (r : ℝ) : (s + (r : EReal)) - (r : EReal) = s := by
  cases s <;> simp [← EReal.coe_add, ← EReal.coe_sub]

private lemma epiFilter_add_coe_of_continuousAt {E : Type*} [TopologicalSpace E] (f : E → EReal)
    {h : E → ℝ} {x : E} (hh : ContinuousAt h x) :
    epiFilter (fun y ↦ f y + (h y : EReal)) x = epiFilter f x := by
  have hcoe₁ : ContinuousAt (fun p : E × EReal ↦ (h p.1 : EReal)) (x, f x) :=
    continuous_coe_real_ereal.continuousAt.comp (hh.comp continuousAt_fst)
  have hcoe₂ : ContinuousAt (fun p : E × EReal ↦ ((-h p.1 : ℝ) : EReal))
      (x, f x + (h x : EReal)) :=
    continuous_coe_real_ereal.continuousAt.comp (continuousAt_neg.comp (hh.comp continuousAt_fst))
  have hφ : ContinuousAt (fun p : E × EReal ↦ p.2 + (h p.1 : EReal)) (x, f x) :=
    (EReal.continuousAt_add (.inr (EReal.coe_ne_bot (h x)))
      (.inr (EReal.coe_ne_top (h x)))).comp (continuousAt_snd.prodMk hcoe₁)
  have hψ : ContinuousAt (fun p : E × EReal ↦ p.2 - (h p.1 : EReal))
      (x, f x + (h x : EReal)) := by
    simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot (-h x)))
      (.inr (EReal.coe_ne_top (-h x)))).comp (continuousAt_snd.prodMk hcoe₂)
  exact epiFilter_fiber_eq hφ hψ (fun _ ↦ rfl)
    (fun y ↦ (ereal_add_coe_sub_coe (f y) (h y)).symm)

private lemma ereal_coe_pos_inv_mul_cancel {c : ℝ} (hc : 0 < c) (z : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z := by
  cases z with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private lemma ereal_coe_pos_mul_inv_cancel {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * z) = z := by
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]

private lemma epiFilter_const_mul {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 < c)
    (f : E → EReal) (x : E) :
    epiFilter (fun y ↦ (c : EReal) * f y) x = epiFilter f x := by
  have hc0 : (c : EReal) ≠ 0 := EReal.coe_ne_zero.2 hc.ne'
  have hcinv0 : ((c⁻¹ : ℝ) : EReal) ≠ 0 := EReal.coe_ne_zero.2 (inv_pos.2 hc).ne'
  exact epiFilter_fiber_eq
    ((EReal.continuousAt_mul (.inl hc0) (.inl hc0) (.inl (EReal.coe_ne_bot c))
      (.inl (EReal.coe_ne_top c))).comp (continuousAt_const.prodMk continuousAt_snd))
    ((EReal.continuousAt_mul (.inl hcinv0) (.inl hcinv0) (.inl (EReal.coe_ne_bot c⁻¹))
      (.inl (EReal.coe_ne_top c⁻¹))).comp (continuousAt_const.prodMk continuousAt_snd))
    (fun _ ↦ rfl) (fun y ↦ (ereal_coe_pos_inv_mul_cancel hc (f y)).symm)

private lemma tendsto_add_epiFilter {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (f : E → EReal) (x₀ x : E) :
    Tendsto (fun y ↦ x₀ + y) (epiFilter (fun z ↦ f (x₀ + z)) x) (epiFilter f (x₀ + x)) := by
  rw [epiFilter_def, epiFilter_def, tendsto_comap_iff]
  exact (((continuous_const.add continuous_fst).prodMk continuous_snd).tendsto
    (x, f (x₀ + x))).comp tendsto_comap

private lemma tendsto_sub_epiFilter {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (f : E → EReal) (x₀ x : E) :
    Tendsto (fun y ↦ y - x₀) (epiFilter f (x₀ + x)) (epiFilter (fun z ↦ f (x₀ + z)) x) := by
  rw [epiFilter_def, epiFilter_def, tendsto_comap_iff,
    show ((fun y ↦ (y, f (x₀ + y))) ∘ fun y ↦ y - x₀) =
      (fun p : E × EReal ↦ (p.1 - x₀, p.2)) ∘ fun y ↦ (y, f y) from
      funext fun y ↦ Prod.ext rfl (by simp)]
  have hcont : Continuous (fun p : E × EReal ↦ (p.1 - x₀, p.2)) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  exact (by simpa [add_sub_cancel_left] using hcont.tendsto (x₀ + x, f (x₀ + x)) :
    Tendsto (fun p : E × EReal ↦ (p.1 - x₀, p.2))
      (𝓝 (x₀ + x, f (x₀ + x))) (𝓝 (x, f (x₀ + x)))).comp tendsto_comap

/-- Closed-ball infimum $\inf_{w \in \overline{\mathbb{B}}(z, r)} f(w)$ in $\overline{\mathbb{R}}$.
-/
noncomputable def ballInf {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal) (z : E) (r : ℝ) :
    EReal := ⨅ w ∈ Metric.closedBall z r, f w

/-- Definitional unfolding of `ballInf`. -/
theorem ballInf_def {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal) (z : E) (r : ℝ) :
    ballInf f z r = ⨅ w ∈ Metric.closedBall z r, f w := rfl

/-- Bounding `ballInf f z r` above by `f w` for any $w \in \overline{\mathbb{B}}(z, r)$. -/
theorem ballInf_le {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal} {z w : E} {r : ℝ}
    (hw : w ∈ Metric.closedBall z r) : ballInf f z r ≤ f w := biInf_le f hw

/-- Characterization of lower bounds on `ballInf f z r`. -/
theorem le_ballInf_iff {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal} {z : E} {r : ℝ}
    {a : EReal} : a ≤ ballInf f z r ↔ ∀ w ∈ Metric.closedBall z r, a ≤ f w := le_iInf₂_iff

private lemma exists_lt_of_ballInf_lt {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal}
    {z : E} {r : ℝ} {b : EReal} (h : ballInf f z r < b) :
    ∃ w ∈ Metric.closedBall z r, f w < b := by by_contra! hge; exact h.not_ge (le_ballInf_iff.2 hge)

private lemma ballInf_mono_radius {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal) (z : E)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : ballInf f z r₂ ≤ ballInf f z r₁ :=
  le_ballInf_iff.2 fun _ hw ↦ ballInf_le (Metric.closedBall_subset_closedBall hr hw)

end EpigraphFilterAndBallInf

/-! ### Clarke--Rockafellar Directional Derivatives -/

section DirectionalDerivative

/-- The $\varepsilon$-regularized Clarke--Rockafellar directional difference quotient upper limit
$f^\circ_\varepsilon(x; h)$ for $f : E \to \overline{\mathbb{R}}$ at $x$ in direction $h$. -/
noncomputable def clarkeRockafellarEpsDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x h : E) (ε : ℝ) : EReal :=
  Filter.limsup (fun p : E × ℝ ↦ (ballInf f (p.1 + p.2 • h) (p.2 * ε) - f p.1) / (p.2 : EReal))
    (epiFilter f x ×ˢ 𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `clarkeRockafellarEpsDirDeriv`. -/
theorem clarkeRockafellarEpsDirDeriv_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x h : E) (ε : ℝ) :
    clarkeRockafellarEpsDirDeriv f x h ε = Filter.limsup
      (fun p : E × ℝ ↦ (ballInf f (p.1 + p.2 • h) (p.2 * ε) - f p.1) / (p.2 : EReal))
      (epiFilter f x ×ˢ 𝓝[>] (0 : ℝ)) := rfl

/-- The Clarke--Rockafellar generalized directional derivative
$f^\circ(x; h) := \sup_{\varepsilon > 0} f^\circ_\varepsilon(x; h)$. -/
noncomputable def clarkeRockafellarDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x h : E) : EReal :=
  ⨆ ε : {ε : ℝ // 0 < ε}, clarkeRockafellarEpsDirDeriv f x h ε.val

/-- Definitional unfolding of `clarkeRockafellarDirDeriv`. -/
theorem clarkeRockafellarDirDeriv_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x h : E) :
    clarkeRockafellarDirDeriv f x h =
      ⨆ ε : {ε : ℝ // 0 < ε}, clarkeRockafellarEpsDirDeriv f x h ε.val := rfl

private lemma limsup_comp_le_of_tendsto_ereal {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_le_limsup_of_eventually {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_add_coe {α : Type*} {l : Filter α} [l.NeBot]
    (u : α → EReal) (c : ℝ) :
    Filter.limsup (fun x ↦ u x + (c : EReal)) l = Filter.limsup u l + (c : EReal) := by
  refine le_antisymm ?_ ?_
  · have h := EReal.limsup_add_le (u := u) (v := fun _ ↦ (c : EReal)) (f := l)
      (.inr (by rw [Filter.limsup_const]; exact EReal.coe_ne_top c))
      (.inr (by rw [Filter.limsup_const]; exact EReal.coe_ne_bot c))
    rwa [Filter.limsup_const] at h
  · have h := EReal.le_limsup_add (u := u) (v := fun _ ↦ (c : EReal)) (f := l)
    rwa [Filter.liminf_const] at h

private lemma clarkeRockafellarEpsDirDeriv_antitone {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x h : E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    clarkeRockafellarEpsDirDeriv f x h ε₂ ≤ clarkeRockafellarEpsDirDeriv f x h ε₁ := by
  rw [clarkeRockafellarEpsDirDeriv_def, clarkeRockafellarEpsDirDeriv_def]
  refine limsup_le_limsup ?_
  filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hp.2.le) (EReal.sub_le_sub
    (ballInf_mono_radius f (p.1 + p.2 • h) (mul_le_mul_of_nonneg_left hε hp.2.le)) le_rfl)

private lemma le_clarkeRockafellarDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x h : E) {ε : ℝ} (hε : 0 < ε) :
    clarkeRockafellarEpsDirDeriv f x h ε ≤ clarkeRockafellarDirDeriv f x h :=
  le_iSup (fun δ : {δ : ℝ // 0 < δ} ↦ clarkeRockafellarEpsDirDeriv f x h δ.val) ⟨ε, hε⟩

private lemma ereal_div_coe_le_coe_iff {a : EReal} {r t : ℝ} (ht : 0 < t) :
    a / (t : EReal) ≤ (r : EReal) ↔ a ≤ ((t * r : ℝ) : EReal) := by
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 ht) (EReal.coe_ne_top t), ← EReal.coe_mul]

private lemma coe_le_ereal_div_coe_iff {a : EReal} {r t : ℝ} (ht : 0 < t) :
    (r : EReal) ≤ a / (t : EReal) ↔ ((t * r : ℝ) : EReal) ≤ a := by
  rw [EReal.le_div_iff_mul_le (EReal.coe_pos.2 ht) (EReal.coe_ne_top t), ← EReal.coe_mul,
    mul_comm]

private lemma ereal_div_coe_lt_coe_iff {a : EReal} {r t : ℝ} (ht : 0 < t) :
    a / (t : EReal) < (r : EReal) ↔ a < ((t * r : ℝ) : EReal) := by
  rw [EReal.div_lt_iff (EReal.coe_pos.2 ht) (EReal.coe_ne_top t), ← EReal.coe_mul, mul_comm]

private lemma closedBall_add_smul_subset_of_mem_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} {U : Set E} (hU : U ∈ 𝓝 x) (u : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ t_max > (0 : ℝ), ∀ {y : E} {t : ℝ},
      y ∈ Metric.ball x (r / 2) → t ∈ Ioo 0 t_max →
        Metric.closedBall (y + t • u) (t * ε) ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, r / (2 * (‖u‖ + ε + 1)), by positivity, fun {y t} hy ⟨ht₀, ht_lt⟩ w hw ↦ hball ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [Metric.mem_ball, dist_eq_norm, show w - x = (w - (y + t • u)) + t • u + (y - x) by abel]
  have h1 : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht₀.le]
  have h2 : t * (‖u‖ + ε + 1) < r / 2 :=
    (mul_lt_mul_of_pos_right ht_lt (by positivity)).trans_eq (by field_simp)
  have h3 : ‖y - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  calc ‖(w - (y + t • u)) + t • u + (y - x)‖
      ≤ (‖w - (y + t • u)‖ + ‖t • u‖) + ‖y - x‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < r / 2 + r / 2 := by linarith
    _ = r := add_halves r

private lemma ereal_le_of_forall_sub_pos_le {z : EReal} {L : ℝ}
    (h : ∀ δ > (0 : ℝ), ((L - δ : ℝ) : EReal) ≤ z) : (L : EReal) ≤ z := by
  cases z with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 (h 1 zero_lt_one)))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun δ hδ ↦ by linarith [EReal.coe_le_coe_iff.1 (h δ hδ)]

private lemma ereal_le_of_forall_le_add_pos {z : EReal} {L : ℝ}
    (h : ∀ δ > (0 : ℝ), z ≤ ((L + δ : ℝ) : EReal)) : z ≤ (L : EReal) := by
  cases z with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 (h 1 zero_lt_one)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun δ hδ ↦ by linarith [EReal.coe_le_coe_iff.1 (h δ hδ)]

private lemma eventually_ballInf_coe_ge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} {h : E → ℝ} {x : E} (hK : IsLocallyLipschitzWithAt K h x) (v : E) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      (((h (p.1 + p.2 • v) - h p.1) / p.2 - K * ε : ℝ) : EReal) ≤
        (ballInf (fun z ↦ (h z : EReal)) (p.1 + p.2 • v) (p.2 * ε) - (h p.1 : EReal)) /
          (p.2 : EReal) := by
  have hK0 : 0 ≤ K := hK.nonneg
  rcases hK with ⟨_, U, hU, hlip⟩
  obtain ⟨r, hr, t_max, ht_max, hsub⟩ := closedBall_add_smul_subset_of_mem_nhds hU v hε
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr))
    (Ioo_mem_nhdsGT ht_max)] with p ⟨hy, ht₀, ht_lt⟩
  have hyt_U := hsub hy ⟨ht₀, ht_lt⟩ (Metric.mem_closedBall_self (mul_pos ht₀ hε).le)
  have hsub_le : ((h (p.1 + p.2 • v) - K * (p.2 * ε) : ℝ) : EReal) ≤
      ballInf (fun z ↦ (h z : EReal)) (p.1 + p.2 • v) (p.2 * ε) := by
    refine le_ballInf_iff.2 fun w hw ↦ EReal.coe_le_coe_iff.2 ?_
    have h1 := (le_abs_self (h (p.1 + p.2 • v) - h w)).trans
      (hlip _ hyt_U _ (hsub hy ⟨ht₀, ht_lt⟩ hw))
    have h2 : K * ‖p.1 + p.2 • v - w‖ ≤ K * (p.2 * ε) := mul_le_mul_of_nonneg_left
      (by rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hw) hK0
    linarith
  have heq : p.2 * ((h (p.1 + p.2 • v) - h p.1) / p.2 - K * ε) =
      (h (p.1 + p.2 • v) - K * (p.2 * ε)) - h p.1 := by field_simp [ht₀.ne']; ring
  exact (coe_le_ereal_div_coe_iff ht₀).2
    (by rw [heq, EReal.coe_sub]; exact EReal.sub_le_sub hsub_le le_rfl)

/-- Coincidence of `clarkeRockafellarDirDeriv` with `clarkeDirDeriv` for locally Lipschitz
functions on real seminormed spaces. -/
theorem clarkeRockafellarDirDeriv_coe_eq_clarkeDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} {x : E} (hh : IsLocallyLipschitzAt h x) (v : E) :
    clarkeRockafellarDirDeriv (fun z ↦ (h z : EReal)) x v = clarkeDirDeriv h x v := by
  obtain ⟨K, hK⟩ := hh
  have hepi : epiFilter (fun z ↦ (h z : EReal)) x = 𝓝 x :=
    epiFilter_eq_nhds_of_continuousAt (continuous_coe_real_ereal.continuousAt.comp hK.continuousAt)
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨ε, hε⟩ ↦ ?_
    rw [clarkeRockafellarEpsDirDeriv_def, hepi, clarkeDirDeriv_def]
    refine limsup_le_limsup ?_
    filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
    rw [ereal_div_coe_le_coe_iff hp.2, mul_div_cancel₀ _ hp.2.ne', EReal.coe_sub]
    exact EReal.sub_le_sub (ballInf_le (Metric.mem_closedBall_self (mul_pos hp.2 hε).le)) le_rfl
  · rw [← hK.coe_toReal_clarkeDirDeriv v]
    set L : ℝ := (clarkeDirDeriv h x v).toReal
    refine ereal_le_of_forall_sub_pos_le fun δ hδ ↦ ?_
    set ε : ℝ := δ / (K + 1)
    have hε : 0 < ε := div_pos hδ (by linarith [hK.nonneg])
    have hKε : K * ε ≤ δ := by
      dsimp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by linarith [hK.nonneg])]
      nlinarith [hK.nonneg]
    refine le_trans ?_ (le_clarkeRockafellarDirDeriv (fun z ↦ (h z : EReal)) x v hε)
    rw [clarkeRockafellarEpsDirDeriv_def, hepi]
    have h1 : ((L - K * ε : ℝ) : EReal) = clarkeDirDeriv h x v + (((-(K * ε) : ℝ) : EReal)) := by
      dsimp only [L]; rw [sub_eq_add_neg, EReal.coe_add, hK.coe_toReal_clarkeDirDeriv v]
    refine (EReal.coe_le_coe_iff.2 (by linarith : L - δ ≤ L - K * ε)).trans (h1.trans_le ?_)
    have hfn : (fun p : E × ℝ ↦ (((h (p.1 + p.2 • v) - h p.1) / p.2 - K * ε : ℝ) : EReal)) =
        fun p : E × ℝ ↦
          (((h (p.1 + p.2 • v) - h p.1) / p.2 : ℝ) : EReal) + ((-(K * ε) : ℝ) : EReal) := by
      ext p; rw [← EReal.coe_add, sub_eq_add_neg]
    rw [show clarkeDirDeriv h x v + (((-(K * ε) : ℝ) : EReal)) = Filter.limsup (fun p : E × ℝ ↦
        (((h (p.1 + p.2 • v) - h p.1) / p.2 - K * ε : ℝ) : EReal)) (𝓝 x ×ˢ 𝓝[>] 0) from by
      rw [hfn, clarkeDirDeriv_def, ereal_limsup_add_coe]]
    exact limsup_le_limsup (eventually_ballInf_coe_ge hK v hε)

/-- At a finite value $f(x) \in \mathbb{R}$, the Clarke--Rockafellar directional derivative in
direction $0$ satisfies $f^\circ(x; 0) \le 0$. -/
theorem clarkeRockafellarDirDeriv_zero_right_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) {x : E} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    clarkeRockafellarDirDeriv f x 0 ≤ 0 := by
  rw [clarkeRockafellarDirDeriv_def]
  refine iSup_le fun ⟨ε, hε⟩ ↦ ?_
  rw [clarkeRockafellarEpsDirDeriv_def]
  refine ereal_limsup_le_of_eventually ?_
  filter_upwards [prod_mem_prod (eventually_ne_bot_ne_top_epiFilter f hbot htop)
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p ⟨⟨hy_bot, hy_top⟩, ht_pos⟩
  rw [smul_zero, add_zero, ← EReal.coe_zero, ereal_div_coe_le_coe_iff ht_pos, mul_zero,
    EReal.coe_zero, ← EReal.coe_toReal hy_top hy_bot, EReal.sub_nonpos]
  exact (ballInf_le (Metric.mem_closedBall_self (mul_pos ht_pos hε).le)).trans_eq
    (EReal.coe_toReal hy_top hy_bot).symm

private lemma ereal_coe_pos_mul_div_coe {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (z : EReal) :
    (c : EReal) * (z / (t : EReal)) = z / ((c⁻¹ * t : ℝ) : EReal) := by
  change (c : EReal) * (z * (t : EReal)⁻¹) = z * ((c⁻¹ * t : ℝ) : EReal)⁻¹
  rw [← EReal.coe_inv t, ← EReal.coe_inv (c⁻¹ * t), ← mul_assoc, mul_comm (c : EReal) z,
    mul_assoc, ← EReal.coe_mul]
  congr 2; field_simp [hc.ne', ht.ne']

/-- Positive directional homogeneity of `clarkeRockafellarDirDeriv`: for $c > 0$,
$f^\circ(x; c v) = c\, f^\circ(x; v)$. -/
theorem clarkeRockafellarDirDeriv_smul_right_of_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x v : E) {c : ℝ} (hc : 0 < c) :
    clarkeRockafellarDirDeriv f x (c • v) = (c : EReal) * clarkeRockafellarDirDeriv f x v := by
  have hle : ∀ (w : E) {a : ℝ}, 0 < a →
      clarkeRockafellarDirDeriv f x (a • w) ≤ (a : EReal) * clarkeRockafellarDirDeriv f x w := by
    intro w a ha
    rw [clarkeRockafellarDirDeriv_def]
    refine iSup_le fun ⟨ε, hε⟩ ↦ le_trans ?_
      (mul_le_mul_of_nonneg_left (le_clarkeRockafellarDirDeriv f x w (div_pos hε ha))
        (EReal.coe_nonneg.2 ha.le))
    rw [clarkeRockafellarEpsDirDeriv_def, clarkeRockafellarEpsDirDeriv_def,
      ← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha.le)
        (EReal.coe_ne_top a)]
    have hmap : Tendsto (fun p : E × ℝ ↦ (p.1, a * p.2))
        (epiFilter f x ×ˢ 𝓝[>] (0 : ℝ)) (epiFilter f x ×ˢ 𝓝[>] (0 : ℝ)) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have hmul0 : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [mul_zero] using
            ((continuous_const_mul a).tendsto (0 : ℝ)).mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        exact hmul0.comp tendsto_snd
      · filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
        exact mul_pos ha hp.2
    have hcomp := limsup_comp_le_of_tendsto_ereal hmap (fun p : E × ℝ ↦
      (a : EReal) * ((ballInf f (p.1 + p.2 • w) (p.2 * (ε / a)) - f p.1) / (p.2 : EReal)))
    refine (limsup_le_limsup ?_).trans hcomp
    filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
    rw [ereal_coe_pos_mul_div_coe ha (mul_pos ha hp.2),
      show a⁻¹ * (a * p.2) = p.2 from by field_simp [ha.ne'],
      show (a * p.2) * (ε / a) = p.2 * ε from by field_simp [ha.ne'],
      smul_smul, mul_comm p.2 a]
  refine le_antisymm (hle v hc) ?_
  have hinv := hle (c • v) (inv_pos.2 hc)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  exact (mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.2 hc.le)).trans_eq
    (ereal_coe_pos_mul_inv_cancel hc _)

private lemma clarkeRockafellarDirDeriv_add_le_of_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hf_lsc : LowerSemicontinuousAt f x)
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) {u v : E} {α β : ℝ}
    (hα : clarkeRockafellarDirDeriv f x u < (α : EReal))
    (hβ : clarkeRockafellarDirDeriv f x v < (β : EReal)) :
    clarkeRockafellarDirDeriv f x (u + v) ≤ ((α + β : ℝ) : EReal) := by
  refine iSup_le fun ⟨ε, hε⟩ ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨S₁, hS₁, hS₁_lt⟩ := (eventually_lt_of_limsup_lt
    ((le_clarkeRockafellarDirDeriv f x v hε2).trans_lt hβ)).exists_mem
  obtain ⟨V, hV, T₁, hT₁, hVT₁⟩ := mem_prod_iff.1 hS₁
  obtain ⟨t₁, ht₁, hball_t₁⟩ := Metric.mem_nhdsWithin_iff.1 hT₁
  obtain ⟨S₂, hS₂, hS₂_lt⟩ := (eventually_lt_of_limsup_lt
    ((le_clarkeRockafellarDirDeriv f x u hε2).trans_lt hα)).exists_mem
  obtain ⟨U₀, hU₀, T₂, hT₂, hUT₂⟩ := mem_prod_iff.1 hS₂
  obtain ⟨t₄, ht₄, hball_t₄⟩ := Metric.mem_nhdsWithin_iff.1 hT₂
  obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
  set r₀ : ℝ := (f x).toReal
  have hr₀ : (r₀ : EReal) = f x := EReal.coe_toReal htop hbot
  rw [← hr₀, nhds_prod_eq] at hW
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_prod_iff.1 hW
  obtain ⟨η, hη, hball_η⟩ := Metric.mem_nhds_iff.1
    (by rwa [EReal.nhds_coe, Filter.mem_map] at hW₂ : ((↑) : ℝ → EReal) ⁻¹' W₂ ∈ 𝓝 r₀)
  obtain ⟨δ₂, hδ₂, hball_δ₂⟩ := Metric.mem_nhds_iff.1
    (hf_lsc _ (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith : ((r₀ - η : ℝ) : EReal) < f x))
  obtain ⟨r₁, hr₁, t₃, ht₃, hsub₁⟩ := closedBall_add_smul_subset_of_mem_nhds
    (Filter.inter_mem hW₁ (Metric.ball_mem_nhds x hδ₂)) u hε2
  set t₂ : ℝ := (η / 2) / (|α| + 1)
  have ht₂ : 0 < t₂ := by positivity
  set t_max : ℝ := min t₁ (min t₂ (min t₃ t₄))
  have ht_max : 0 < t_max := lt_min ht₁ (lt_min ht₂ (lt_min ht₃ ht₄))
  rw [clarkeRockafellarEpsDirDeriv_def]
  refine ereal_limsup_le_of_eventually ?_
  filter_upwards [prod_mem_prod (Filter.inter_mem hU₀ (Filter.inter_mem
    (epiFilter_le_nhds f x (Metric.ball_mem_nhds x (half_pos hr₁)))
    (Filter.inter_mem (tendsto_self_epiFilter f x (gt_mem_nhds
      (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith : f x < ((r₀ + η / 2 : ℝ) : EReal))))
      (tendsto_self_epiFilter f x (lt_mem_nhds
        (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith : ((r₀ - η : ℝ) : EReal) < f x))))))
    (Ioo_mem_nhdsGT ht_max)] with p ⟨⟨hyU₀, hy_ball, hy_lt, hy_gt⟩, ht₀, ht_lt⟩
  have hmem_T : ∀ {t_b : ℝ} {T : Set ℝ}, p.2 < t_b → Metric.ball 0 t_b ∩ Ioi 0 ⊆ T → p.2 ∈ T :=
    fun hpt hb ↦ hb ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht₀] using hpt, ht₀⟩
  have ht_t₁ : p.2 ∈ T₁ := hmem_T (ht_lt.trans_le (min_le_left _ _)) hball_t₁
  have ht_t₄ : p.2 ∈ T₂ := hmem_T
    (ht_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    hball_t₄
  have ht_t₃ : p.2 < t₃ :=
    ht_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hy_bot : f p.1 ≠ ⊥ := ne_bot_of_gt hy_gt
  have hy_top : f p.1 ≠ ⊤ := ne_top_of_lt hy_lt
  have hru := hS₂_lt (p.1, p.2) (hUT₂ ⟨hyU₀, ht_t₄⟩)
  rw [ereal_div_coe_lt_coe_iff ht₀, EReal.sub_lt_iff (.inl hy_bot) (.inl hy_top),
    ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add] at hru
  obtain ⟨z, hz_mem, hz_lt⟩ := exists_lt_of_ballInf_lt hru
  obtain ⟨hzW₁, hz_ball⟩ := hsub₁ hy_ball ⟨ht₀, ht_t₃⟩ hz_mem
  have hz_gt : ((r₀ - η : ℝ) : EReal) < f z := hball_δ₂ hz_ball
  have hy_real : (f p.1).toReal < r₀ + η / 2 := by
    have hy_lt' : f p.1 < ((r₀ + η / 2 : ℝ) : EReal) := hy_lt
    rwa [← EReal.coe_toReal hy_top hy_bot, EReal.coe_lt_coe_iff] at hy_lt'
  have hz_lt_hi : f z < ((r₀ + η : ℝ) : EReal) := by
    have ht_t₂ : p.2 < t₂ := ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hta : p.2 * α < η / 2 :=
      ((mul_le_mul_of_nonneg_left (le_abs_self α) ht₀.le).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : |α| ≤ |α| + 1)
          ht₀.le)).trans_lt
        ((mul_lt_mul_of_pos_right ht_t₂ (by positivity)).trans_eq (by dsimp only [t₂]; field_simp))
    refine hz_lt.trans ?_; rw [EReal.coe_lt_coe_iff]; linarith
  have hz_bot : f z ≠ ⊥ := ne_bot_of_gt hz_gt
  have hz_top : f z ≠ ⊤ := ne_top_of_lt hz_lt_hi
  have hzV : z ∈ V := by
    refine hWV (hW₁₂ ⟨hzW₁, ?_⟩)
    change f z ∈ W₂
    rw [← EReal.coe_toReal hz_top hz_bot] at hz_gt hz_lt_hi ⊢
    rw [EReal.coe_lt_coe_iff] at hz_gt hz_lt_hi
    exact hball_η (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith,
      by linarith⟩)
  have hrv := hS₁_lt (z, p.2) (hVT₁ ⟨hzV, ht_t₁⟩)
  rw [ereal_div_coe_lt_coe_iff ht₀, EReal.sub_lt_iff (.inl hz_bot) (.inl hz_top),
    ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add] at hrv
  obtain ⟨w, hw_mem, hw_lt⟩ := exists_lt_of_ballInf_lt hrv
  have hw_ball : w ∈ Metric.closedBall (p.1 + p.2 • (u + v)) (p.2 * ε) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_mem hw_mem ⊢
    rw [show w - (p.1 + p.2 • (u + v)) = (w - (z + p.2 • v)) + (z - (p.1 + p.2 • u)) by
      rw [smul_add]; abel]
    exact (norm_add_le _ _).trans (by linarith)
  rw [ereal_div_coe_le_coe_iff ht₀, EReal.sub_le_iff_le_add (.inl hy_bot) (.inl hy_top),
    ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add]
  refine (ballInf_le hw_ball).trans (hw_lt.le.trans ?_)
  rw [EReal.coe_le_coe_iff]
  rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_lt_coe_iff] at hz_lt
  linarith

/-- Directional subadditivity of `clarkeRockafellarDirDeriv`: when $f$ is lower semicontinuous at
$x$, $f(x) \in \mathbb{R}$, and $f^\circ(x; \cdot)$ never takes $-\infty$,
$f^\circ(x; u + v) \le f^\circ(x; u) + f^\circ(x; v)$. -/
theorem clarkeRockafellarDirDeriv_add_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hf_lsc : LowerSemicontinuousAt f x)
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hnot_bot : ∀ w : E, clarkeRockafellarDirDeriv f x w ≠ ⊥) (u v : E) :
    clarkeRockafellarDirDeriv f x (u + v) ≤
      clarkeRockafellarDirDeriv f x u + clarkeRockafellarDirDeriv f x v := by
  rcases eq_or_ne (clarkeRockafellarDirDeriv f x u) ⊤ with hu | hu
  · rw [hu, EReal.top_add_of_ne_bot (hnot_bot v)]; exact le_top
  rcases eq_or_ne (clarkeRockafellarDirDeriv f x v) ⊤ with hv | hv
  · rw [hv, EReal.add_top_of_ne_bot (hnot_bot u)]; exact le_top
  set a : ℝ := (clarkeRockafellarDirDeriv f x u).toReal
  set b : ℝ := (clarkeRockafellarDirDeriv f x v).toReal
  have ha : (a : EReal) = clarkeRockafellarDirDeriv f x u := EReal.coe_toReal hu (hnot_bot u)
  have hb : (b : EReal) = clarkeRockafellarDirDeriv f x v := EReal.coe_toReal hv (hnot_bot v)
  rw [← ha, ← hb, ← EReal.coe_add]
  refine ereal_le_of_forall_le_add_pos fun δ hδ ↦ ?_
  exact (clarkeRockafellarDirDeriv_add_le_of_lt hf_lsc hbot htop
    (ha ▸ EReal.coe_lt_coe_iff.2 (show a < a + δ / 2 by linarith))
    (hb ▸ EReal.coe_lt_coe_iff.2 (show b < b + δ / 2 by linarith))).trans_eq
    (EReal.coe_eq_coe_iff.2 (by ring))

private lemma ereal_sub_add_coe_le_add {A B : EReal} {r hy C : ℝ} (h : A ≤ B + (C : EReal)) :
    A - ((r + hy : ℝ) : EReal) ≤ (B - (r : EReal)) + ((C - hy : ℝ) : EReal) := by
  cases B with
  | bot => rw [EReal.bot_add] at h; rw [le_bot_iff.1 h, EReal.bot_sub]; simp
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe]; exact le_top
  | coe b =>
    rw [← EReal.coe_add] at h
    cases A with
    | bot => rw [EReal.bot_sub]; exact bot_le
    | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 h))
    | coe a => rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
               rw [EReal.coe_le_coe_iff] at h; linarith

private lemma eventually_ballInf_add_coe_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) {x : E} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) {K : ℝ}
    {h : E → ℝ} (hK : IsLocallyLipschitzWithAt K h x) (u : E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : E × ℝ in epiFilter f x ×ˢ 𝓝[>] (0 : ℝ),
      (ballInf (fun z ↦ f z + (h z : EReal)) (p.1 + p.2 • u) (p.2 * δ) -
        (f p.1 + (h p.1 : EReal))) / (p.2 : EReal) ≤
      (ballInf f (p.1 + p.2 • u) (p.2 * δ) - f p.1) / (p.2 : EReal) +
        (((h (p.1 + p.2 • u) - h p.1) / p.2 + K * δ : ℝ) : EReal) := by
  have hK0 : 0 ≤ K := hK.nonneg
  rcases hK with ⟨_, U, hU, hlip⟩
  obtain ⟨r, hr, t_max, ht_max, hsub⟩ := closedBall_add_smul_subset_of_mem_nhds hU u hδ
  filter_upwards [prod_mem_prod ((eventually_ne_bot_ne_top_epiFilter f hbot htop).and
    (epiFilter_le_nhds f x (Metric.ball_mem_nhds x (half_pos hr))))
    (Ioo_mem_nhdsGT ht_max)] with p ⟨⟨⟨hy_bot, hy_top⟩, hy_ball⟩, ⟨ht₀, ht_lt⟩⟩
  have hyt_U := hsub hy_ball ⟨ht₀, ht_lt⟩ (Metric.mem_closedBall_self (mul_pos ht₀ hδ).le)
  have hball_le : ballInf (fun z ↦ f z + (h z : EReal)) (p.1 + p.2 • u) (p.2 * δ) ≤
      ballInf f (p.1 + p.2 • u) (p.2 * δ) + ((h (p.1 + p.2 • u) + K * (p.2 * δ) : ℝ) : EReal) := by
    rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      le_ballInf_iff]
    intro w hw
    have hw_norm : ‖w - (p.1 + p.2 • u)‖ ≤ p.2 * δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h1 := (le_abs_self (h w - h (p.1 + p.2 • u))).trans
      (hlip w (hsub hy_ball ⟨ht₀, ht_lt⟩ hw) _ hyt_U)
    have h2 : K * ‖w - (p.1 + p.2 • u)‖ ≤ K * (p.2 * δ) := mul_le_mul_of_nonneg_left hw_norm hK0
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    exact (ballInf_le (f := fun z ↦ f z + (h z : EReal)) hw).trans
      (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (by linarith)))
  have hsub_ineq := ereal_sub_add_coe_le_add (r := (f p.1).toReal) (hy := h p.1) hball_le
  rw [EReal.coe_add, EReal.coe_toReal hy_top hy_bot] at hsub_ineq
  refine (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 ht₀.le) hsub_ineq).trans_eq ?_
  rw [EReal.add_div_of_nonneg_right (EReal.coe_nonneg.2 ht₀.le)]
  congr 1; rw [← EReal.coe_div]; congr 1; field_simp [ht₀.ne']; ring

/-- Subadditivity of `clarkeRockafellarDirDeriv` for $f + h$ when $h : E \to \mathbb{R}$ is
locally Lipschitz at $x$ and $f(x) \in \mathbb{R}$:
$(f + h)^\circ(x; u) \le f^\circ(x; u) + h^\circ(x; u)$. -/
theorem clarkeRockafellarDirDeriv_add_coe_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {h : E → ℝ} {x : E} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hh : IsLocallyLipschitzAt h x) (u : E) :
    clarkeRockafellarDirDeriv (fun z ↦ f z + (h z : EReal)) x u ≤
      clarkeRockafellarDirDeriv f x u + clarkeRockafellarDirDeriv (fun z ↦ (h z : EReal)) x u := by
  obtain ⟨K, hK⟩ := hh
  rw [clarkeRockafellarDirDeriv_coe_eq_clarkeDirDeriv ⟨K, hK⟩ u]
  have hepi := epiFilter_add_coe_of_continuousAt f hK.continuousAt
  refine iSup_le fun ⟨ε, hε⟩ ↦ ?_
  have hbound : ∀ δ ∈ Ioo (0 : ℝ) ε,
      clarkeRockafellarEpsDirDeriv (fun z ↦ f z + (h z : EReal)) x u ε ≤
        clarkeRockafellarDirDeriv f x u + clarkeDirDeriv h x u + ((K * δ : ℝ) : EReal) := by
    rintro δ ⟨hδ0, hδε⟩
    refine (clarkeRockafellarEpsDirDeriv_antitone (fun z ↦ f z + (h z : EReal)) x u hδε.le).trans ?_
    rw [clarkeRockafellarEpsDirDeriv_def, hepi]
    set u₁ : E × ℝ → EReal := fun p ↦ (ballInf f (p.1 + p.2 • u) (p.2 * δ) - f p.1) / (p.2 : EReal)
    set u₂ : E × ℝ → EReal := fun p ↦ (((h (p.1 + p.2 • u) - h p.1) / p.2 + K * δ : ℝ) : EReal)
    have hu₁_le := le_clarkeRockafellarDirDeriv f x u hδ0
    have hu₂_le : Filter.limsup u₂ (epiFilter f x ×ˢ 𝓝[>] 0) ≤
        clarkeDirDeriv h x u + ((K * δ : ℝ) : EReal) := by
      have hcomp := limsup_comp_le_of_tendsto_ereal
        (tendsto_id.mono_left
          (Filter.prod_mono (epiFilter_le_nhds f x) (le_refl (𝓝[>] (0 : ℝ))))) u₂
      have hfn : u₂ = fun p : E × ℝ ↦
          (((h (p.1 + p.2 • u) - h p.1) / p.2 : ℝ) : EReal) + ((K * δ : ℝ) : EReal) := by
        ext p; rw [← EReal.coe_add]
      exact hcomp.trans_eq (by rw [hfn, clarkeDirDeriv_def, ereal_limsup_add_coe])
    have hu₂_ne_top : Filter.limsup u₂ (epiFilter f x ×ˢ 𝓝[>] 0) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (EReal.add_ne_top (hK.clarkeDirDeriv_ne_top u) (EReal.coe_ne_top _)) hu₂_le
    have hu₂_ne_bot : Filter.limsup u₂ (epiFilter f x ×ˢ 𝓝[>] 0) ≠ ⊥ := by
      rcases hK with ⟨hK0, U, hU, hlip⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
      refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-(K * ‖u‖) + K * δ))
        (ereal_le_limsup_of_eventually ?_)
      set t₁ : ℝ := r / (2 * (‖u‖ + 1))
      filter_upwards [prod_mem_prod (epiFilter_le_nhds f x (Metric.ball_mem_nhds x (half_pos hr)))
        (Ioo_mem_nhdsGT (by positivity : 0 < t₁))] with p ⟨hy, ht₀, ht_lt⟩
      have hytU : p.1 + p.2 • u ∈ U := by
        refine hball ?_
        have h1 : ‖p.2 • u‖ = p.2 * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht₀.le]
        have h2 : p.2 * ‖u‖ < r / 2 :=
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : ‖u‖ ≤ ‖u‖ + 1)
            ht₀.le).trans_lt
            ((mul_lt_mul_of_pos_right ht_lt (by positivity)).trans_eq
              (by dsimp only [t₁]; field_simp))
        rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
        calc ‖(p.1 - x) + p.2 • u‖ ≤ ‖p.1 - x‖ + p.2 * ‖u‖ := h1 ▸ norm_add_le _ _
          _ < r / 2 + r / 2 := add_lt_add (by simpa [Metric.mem_ball, dist_eq_norm] using hy) h2
          _ = r := add_halves r
      have habs : |h (p.1 + p.2 • u) - h p.1| ≤ K * (p.2 * ‖u‖) := by
        simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le] using
          hlip (p.1 + p.2 • u) hytU p.1 (hball (Metric.ball_subset_ball (half_le_self hr.le) hy))
      have hdiv : -(K * ‖u‖) ≤ (h (p.1 + p.2 • u) - h p.1) / p.2 := by
        rw [le_div_iff₀ ht₀]; linarith [(abs_le.1 habs).1]
      exact EReal.coe_le_coe_iff.2 (by linarith)
    exact ((limsup_le_limsup (eventually_ballInf_add_coe_le f hbot htop hK u hδ0)).trans
      (EReal.limsup_add_le (.inr hu₂_ne_top) (.inr hu₂_ne_bot))).trans
      ((add_le_add hu₁_le hu₂_le).trans_eq (add_assoc _ _ _).symm)
  cases hA : clarkeRockafellarDirDeriv f x u + clarkeDirDeriv h x u with
  | bot => have hle := hbound (ε / 2) ⟨half_pos hε, half_lt_self hε⟩; rwa [hA, EReal.bot_add] at hle
  | top => exact le_top
  | coe a =>
    refine ereal_le_of_forall_le_add_pos fun η hη ↦ ?_
    set δ : ℝ := min (ε / 2) (η / (K + 1))
    have hδ0 : 0 < δ := lt_min (half_pos hε) (div_pos hη (by linarith [hK.nonneg]))
    have hKδ : K * δ ≤ η := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.nonneg).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by linarith [hK.nonneg])]; nlinarith [hK.nonneg])
    have hle := hbound δ ⟨hδ0, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    rw [hA, ← EReal.coe_add] at hle
    exact hle.trans (EReal.coe_le_coe_iff.2 (by linarith))

end DirectionalDerivative

/-! ### Clarke--Rockafellar Subdifferential and F-Regularity -/

section SubdifferentialAndRegularity

/-- The Clarke--Rockafellar subdifferential $\partial f(x)$ of $f : E \to \overline{\mathbb{R}}$ at
$x \in E$, consisting of all $p \in E^*$ with $f(x) \in \mathbb{R}$ and
$p(h) \le f^\circ(x; h)$ for all $h \in E$. -/
def clarkeRockafellarSubdiff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ h : E, (p h : EReal) ≤ clarkeRockafellarDirDeriv f x h}

/-- Definitional unfolding of `clarkeRockafellarSubdiff`. -/
theorem clarkeRockafellarSubdiff_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) :
    clarkeRockafellarSubdiff f x =
      {p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ h : E, (p h : EReal) ≤ clarkeRockafellarDirDeriv f x h} := rfl

/-- Membership characterization for `clarkeRockafellarSubdiff`. -/
@[simp, grind =]
theorem mem_clarkeRockafellarSubdiff_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} {p : E →L[ℝ] ℝ} :
    p ∈ clarkeRockafellarSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ h : E, (p h : EReal) ≤ clarkeRockafellarDirDeriv f x h := Iff.rfl

/-- Where $f(x) = -\infty$, `clarkeRockafellarSubdiff f x` is empty. -/
theorem clarkeRockafellarSubdiff_of_eq_bot {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hx : f x = ⊥) :
    clarkeRockafellarSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hp ↦ hp.1 hx

/-- Where $f(x) = +\infty$, `clarkeRockafellarSubdiff f x` is empty. -/
theorem clarkeRockafellarSubdiff_of_eq_top {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hx : f x = ⊤) :
    clarkeRockafellarSubdiff f x = ∅ := eq_empty_of_forall_notMem fun _ hp ↦ hp.2.1 hx

/-- Effective domain $\mathrm{dom}\,\partial f := \{x \in E : \partial f(x) \neq \emptyset\}$ of the
Clarke--Rockafellar subdifferential. -/
def effDomSubdiff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) : Set E := {x | (clarkeRockafellarSubdiff f x).Nonempty}

/-- Definitional unfolding of `effDomSubdiff`. -/
theorem effDomSubdiff_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) : effDomSubdiff f = {x | (clarkeRockafellarSubdiff f x).Nonempty} := rfl

/-- Membership characterization for `effDomSubdiff`. -/
@[simp, grind =]
theorem mem_effDomSubdiff_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {x : E} :
    x ∈ effDomSubdiff f ↔ (clarkeRockafellarSubdiff f x).Nonempty := Iff.rfl

/-- Every point of $\mathrm{dom}\,\partial f$ belongs to $\mathrm{dom}(f)$. -/
theorem effDomSubdiff_subset_effDom {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) : effDomSubdiff f ⊆ effDom f := fun _ ⟨_, hp⟩ ↦ hp.2.1

/-- For a locally Lipschitz function $h : E \to \mathbb{R}$, `clarkeRockafellarSubdiff` coincides
with `clarkeSubdiff`. -/
theorem clarkeRockafellarSubdiff_coe_eq_clarkeSubdiff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} {x : E} (hh : IsLocallyLipschitzAt h x) :
    clarkeRockafellarSubdiff (fun z ↦ (h z : EReal)) x = clarkeSubdiff h x := by
  ext p
  simp only [mem_clarkeRockafellarSubdiff_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, clarkeRockafellarDirDeriv_coe_eq_clarkeDirDeriv hh,
    mem_clarkeSubdiff_iff]

/-- For a convex function $h : E \to \mathbb{R}$ continuous at $x$, `clarkeRockafellarSubdiff`
coincides with the convex subdifferential `TauCeti.subdifferential (topDualPairing ℝ E).flip`. -/
theorem clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {x : E}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : ContinuousAt h x) :
    clarkeRockafellarSubdiff (fun z ↦ (h z : EReal)) x =
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (h z : EReal)) x :=
  (clarkeRockafellarSubdiff_coe_eq_clarkeSubdiff
    (isLocallyLipschitzAt_of_convexOn_of_continuousAt hh_conv hh_cont)).trans
    (clarkeSubdiff_eq_subdifferential_of_convexOn hh_conv hh_cont)

private lemma ereal_coe_mul_sub_coe_mul {c : ℝ} (hc : 0 < c) (u v : EReal) :
    (c : EReal) * u - (c : EReal) * v = (c : EReal) * (u - v) := by
  cases u <;> cases v <;> simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc,
    ← EReal.coe_mul, ← EReal.coe_sub, mul_sub]

private lemma ballInf_const_mul {E : Type*} [SeminormedAddCommGroup E] {c : ℝ} (hc : 0 < c)
    (f : E → EReal) (z : E) (r : ℝ) :
    ballInf (fun y ↦ (c : EReal) * f y) z r = (c : EReal) * ballInf f z r := by
  refine le_antisymm ?_ (le_ballInf_iff.2 fun w hw ↦
    mul_le_mul_of_nonneg_left (ballInf_le hw) (EReal.coe_nonneg.2 hc.le))
  rw [← ereal_coe_pos_mul_inv_cancel hc (ballInf (fun y ↦ (c : EReal) * f y) z r)]
  refine mul_le_mul_of_nonneg_left (le_ballInf_iff.2 fun w hw ↦ ?_) (EReal.coe_nonneg.2 hc.le)
  rw [← ereal_coe_pos_inv_mul_cancel hc (f w)]
  exact mul_le_mul_of_nonneg_left (ballInf_le hw) (EReal.coe_nonneg.2 (inv_pos.2 hc).le)

private lemma clarkeRockafellarDirDeriv_const_mul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (f : E → EReal) (x h : E) :
    clarkeRockafellarDirDeriv (fun y ↦ (c : EReal) * f y) x h =
      (c : EReal) * clarkeRockafellarDirDeriv f x h := by
  have heps : ∀ ε : ℝ, 0 < ε → clarkeRockafellarEpsDirDeriv (fun y ↦ (c : EReal) * f y) x h ε =
      (c : EReal) * clarkeRockafellarEpsDirDeriv f x h ε := by
    intro ε _
    rw [clarkeRockafellarEpsDirDeriv_def, clarkeRockafellarEpsDirDeriv_def, epiFilter_const_mul hc,
      ← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)]
    congr 1; ext p; rw [ballInf_const_mul hc, ereal_coe_mul_sub_coe_mul hc]
    change ((c : EReal) * (ballInf f (p.1 + p.2 • h) (p.2 * ε) - f p.1)) * (p.2 : EReal)⁻¹ =
      (c : EReal) * ((ballInf f (p.1 + p.2 • h) (p.2 * ε) - f p.1) * (p.2 : EReal)⁻¹)
    rw [mul_assoc]
  refine le_antisymm (iSup_le fun ⟨ε, hε⟩ ↦ (heps ε hε).le.trans
    (mul_le_mul_of_nonneg_left (le_clarkeRockafellarDirDeriv f x h hε) (EReal.coe_nonneg.2 hc.le)))
    ?_
  rw [← ereal_coe_pos_mul_inv_cancel hc
    (clarkeRockafellarDirDeriv (fun y ↦ (c : EReal) * f y) x h)]
  refine mul_le_mul_of_nonneg_left (iSup_le fun ⟨ε, hε⟩ ↦ ?_) (EReal.coe_nonneg.2 hc.le)
  have hle := (heps ε hε).symm.trans_le
    (le_clarkeRockafellarDirDeriv (fun y ↦ (c : EReal) * f y) x h hε)
  exact (ereal_coe_pos_inv_mul_cancel hc (clarkeRockafellarEpsDirDeriv f x h ε)).symm.trans_le
    (mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 (inv_pos.2 hc).le))

/-- Positive scaling invariance of `clarkeRockafellarSubdiff`: for $c > 0$,
$\partial(c f)(x) = c\,\partial f(x)$. -/
theorem clarkeRockafellarSubdiff_const_mul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (f : E → EReal) (x : E) :
    clarkeRockafellarSubdiff (fun y ↦ (c : EReal) * f y) x = c • clarkeRockafellarSubdiff f x := by
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_clarkeRockafellarSubdiff_iff,
    mem_clarkeRockafellarSubdiff_iff]
  have hbot_iff : (c : EReal) * f x ≠ ⊥ ↔ f x ≠ ⊥ := by
    cases hfx : f x <;>
      simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
  have htop_iff : (c : EReal) * f x ≠ ⊤ ↔ f x ≠ ⊤ := by
    cases hfx : f x <;>
      simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
  rw [hbot_iff, htop_iff]
  refine and_congr_right' (and_congr_right' (forall_congr' fun h ↦ ?_))
  rw [clarkeRockafellarDirDeriv_const_mul hc, smul_apply, smul_eq_mul]
  cases clarkeRockafellarDirDeriv f x h with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]; simp only [le_bot_iff, EReal.coe_ne_bot]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]; simp only [le_top]
  | coe r =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun hp ↦ (mul_le_mul_of_nonneg_left hp (inv_pos.2 hc).le).trans_eq
        (inv_mul_cancel_left₀ hc.ne' r),
      fun hp ↦ (mul_inv_cancel_left₀ hc.ne' (p h)).symm.trans_le
        (mul_le_mul_of_nonneg_left hp hc.le)⟩

private lemma ereal_add_coe_sub_add_coe' (u v : EReal) (c : ℝ) :
    (u + (c : EReal)) - (v + (c : EReal)) = u - v := by
  cases u <;> cases v <;> simp [← EReal.coe_add, ← EReal.coe_sub]

private lemma ballInf_add_real_const {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal)
    (c : ℝ) (z : E) (r : ℝ) :
    ballInf (fun y ↦ f y + (c : EReal)) z r = ballInf f z r + (c : EReal) := by
  refine le_antisymm ?_ (le_ballInf_iff.2 fun w hw ↦ add_le_add (ballInf_le hw) le_rfl)
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
    le_ballInf_iff]
  intro w hw
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))]
  exact ballInf_le (f := fun y ↦ f y + (c : EReal)) hw

private lemma clarkeRockafellarDirDeriv_add_real_const {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (c : ℝ) (x h : E) :
    clarkeRockafellarDirDeriv (fun y ↦ f y + (c : EReal)) x h =
      clarkeRockafellarDirDeriv f x h := by
  simp only [clarkeRockafellarDirDeriv_def, clarkeRockafellarEpsDirDeriv_def,
    epiFilter_add_coe_of_continuousAt f continuousAt_const, ballInf_add_real_const,
    ereal_add_coe_sub_add_coe']

/-- Invariance of `clarkeRockafellarSubdiff` under adding a finite real constant. -/
theorem clarkeRockafellarSubdiff_add_real_const {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (c : ℝ) (x : E) :
    clarkeRockafellarSubdiff (fun y ↦ f y + (c : EReal)) x = clarkeRockafellarSubdiff f x := by
  ext p; simp only [mem_clarkeRockafellarSubdiff_iff, clarkeRockafellarDirDeriv_add_real_const]
  have hbot : f x + (c : EReal) ≠ ⊥ ↔ f x ≠ ⊥ := by cases hfx : f x <;> simp [← EReal.coe_add]
  have htop : f x + (c : EReal) ≠ ⊤ ↔ f x ≠ ⊤ := by cases hfx : f x <;> simp [← EReal.coe_add]
  rw [hbot, htop]

/-- Invariance of `clarkeRockafellarSubdiff` under subtracting a finite real constant. -/
theorem clarkeRockafellarSubdiff_sub_real_const {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (c : ℝ) (x : E) :
    clarkeRockafellarSubdiff (fun y ↦ f y - (c : EReal)) x = clarkeRockafellarSubdiff f x := by
  simpa [sub_eq_add_neg, EReal.coe_neg] using clarkeRockafellarSubdiff_add_real_const f (-c) x

private lemma ballInf_shift {E : Type*} [SeminormedAddCommGroup E] (f : E → EReal) (x₀ z : E)
    (r : ℝ) : ballInf (fun y ↦ f (x₀ + y)) z r = ballInf f (x₀ + z) r := by
  refine le_antisymm (le_ballInf_iff.2 fun w hw ↦ ?_) (le_ballInf_iff.2 fun w hw ↦ ?_)
  · simpa [add_sub_cancel] using ballInf_le (f := fun y ↦ f (x₀ + y))
      (by simpa [Metric.mem_closedBall, dist_eq_norm, sub_sub, add_comm] using hw :
        w - x₀ ∈ Metric.closedBall z r)
  · exact ballInf_le (by simpa [Metric.mem_closedBall, dist_eq_norm,
      add_sub_add_left_eq_sub] using hw : x₀ + w ∈ Metric.closedBall (x₀ + z) r)

private lemma clarkeRockafellarDirDeriv_shift {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x₀ x h : E) :
    clarkeRockafellarDirDeriv (fun y ↦ f (x₀ + y)) x h =
      clarkeRockafellarDirDeriv f (x₀ + x) h := by
  have heps : ∀ ε : ℝ, clarkeRockafellarEpsDirDeriv (fun y ↦ f (x₀ + y)) x h ε =
      clarkeRockafellarEpsDirDeriv f (x₀ + x) h ε := by
    intro ε; rw [clarkeRockafellarEpsDirDeriv_def, clarkeRockafellarEpsDirDeriv_def]
    refine le_antisymm ?_ ?_
    · refine le_of_eq_of_le ?_ (limsup_comp_le_of_tendsto_ereal
        ((tendsto_add_epiFilter f x₀ x).prodMap tendsto_id)
        (fun p : E × ℝ ↦ (ballInf f (p.1 + p.2 • h) (p.2 * ε) - f p.1) / (p.2 : EReal)))
      congr 1; ext p; simp [ballInf_shift, add_assoc]
    · refine le_of_eq_of_le ?_ (limsup_comp_le_of_tendsto_ereal
        ((tendsto_sub_epiFilter f x₀ x).prodMap tendsto_id)
        (fun p : E × ℝ ↦
          (ballInf (fun y ↦ f (x₀ + y)) (p.1 + p.2 • h) (p.2 * ε) - f (x₀ + p.1)) / (p.2 : EReal)))
      congr 1; ext p; simp only [Prod.map_fst, Prod.map_snd, id_eq, ballInf_shift, add_sub_cancel]
      congr 3; abel
  simp only [clarkeRockafellarDirDeriv_def, heps]

/-- Translation invariance of `clarkeRockafellarSubdiff`. -/
theorem mem_clarkeRockafellarSubdiff_shift {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x₀ x : E} {p : E →L[ℝ] ℝ} :
    p ∈ clarkeRockafellarSubdiff (fun y ↦ f (x₀ + y)) x ↔
      p ∈ clarkeRockafellarSubdiff f (x₀ + x) := by
  simp only [mem_clarkeRockafellarSubdiff_iff, clarkeRockafellarDirDeriv_shift]

/-- Pointwise Fr\'echet regularity ($F$-regularity): $f : E \to \overline{\mathbb{R}}$ is
$F$-regular at $x$ if its Fr\'echet subdifferential coincides with its Clarke--Rockafellar
subdifferential at $x$. -/
def IsFrechetRegularAt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Prop :=
  frechetSubdiff f x = clarkeRockafellarSubdiff f x

/-- Definitional unfolding of `IsFrechetRegularAt`. -/
theorem isFrechetRegularAt_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) :
    IsFrechetRegularAt f x = (frechetSubdiff f x = clarkeRockafellarSubdiff f x) := rfl

/-- Logical characterization of `IsFrechetRegularAt`. -/
@[simp, grind =]
theorem isFrechetRegularAt_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {x : E} :
    IsFrechetRegularAt f x ↔ frechetSubdiff f x = clarkeRockafellarSubdiff f x := Iff.rfl

/-- Global Fr\'echet regularity ($F$-regularity): $f : E \to \overline{\mathbb{R}}$ is
$F$-regular if it is $F$-regular at every point $x \in E$. -/
def IsFrechetRegular {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) : Prop :=
  ∀ x : E, IsFrechetRegularAt f x

/-- Definitional unfolding of `IsFrechetRegular`. -/
theorem isFrechetRegular_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) :
    IsFrechetRegular f = ∀ x : E, IsFrechetRegularAt f x := rfl

/-- Logical characterization of `IsFrechetRegular`. -/
@[simp, grind =]
theorem isFrechetRegular_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} :
    IsFrechetRegular f ↔ ∀ x : E, IsFrechetRegularAt f x := Iff.rfl

/-- Every Fr\'echet subgradient belongs to the Clarke--Rockafellar subdifferential:
$\partial_F f(x) \subseteq \partial f(x)$. -/
theorem frechetSubdiff_subset_clarkeRockafellarSubdiff {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (x : E) :
    frechetSubdiff f x ⊆ clarkeRockafellarSubdiff f x := by
  intro p hp
  rcases mem_frechetSubdiff_iff.1 hp with ⟨hbot, htop, hfrechet⟩
  refine ⟨hbot, htop, fun h ↦ ereal_le_of_forall_sub_pos_le fun η hη ↦ ?_⟩
  set ε : ℝ := η / (2 * (‖p‖ + 1))
  have hε : 0 < ε := by positivity
  set δ : ℝ := η / (2 * (‖h‖ + ε + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hfrechet δ hδ)
  refine le_trans ?_ (le_clarkeRockafellarDirDeriv f x h hε)
  rw [clarkeRockafellarEpsDirDeriv_def]
  refine le_trans ?_ (limsup_comp_le_of_tendsto_ereal
    ((tendsto_const_pure.mono_right (pure_le_epiFilter f x)).prodMk tendsto_id :
      Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0) (epiFilter f x ×ˢ 𝓝[>] 0))
    (fun q : E × ℝ ↦ (ballInf f (q.1 + q.2 • h) (q.2 * ε) - f q.1) / (q.2 : EReal)))
  refine ereal_le_limsup_of_eventually ?_
  set t_max : ℝ := r / (‖h‖ + ε + 1)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < t_max)] with t ⟨ht₀, ht_lt⟩
  rw [coe_le_ereal_div_coe_iff ht₀, EReal.le_sub_iff_add_le (.inl hbot) (.inl htop),
    ← EReal.coe_toReal htop hbot, ← EReal.coe_add, le_ballInf_iff]
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h1 : ‖t • h‖ = t * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg ht₀.le]
  have hw_norm : ‖w - x‖ ≤ t * (‖h‖ + ε) := by
    rw [show w - x = (w - (x + t • h)) + t • h by abel]; exact (norm_add_le _ _).trans (by linarith)
  have hw_ball : w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt_r : t * (‖h‖ + ε + 1) < r :=
      (mul_lt_mul_of_pos_right ht_lt (by positivity)).trans_eq (by dsimp only [t_max]; field_simp)
    nlinarith
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hball hw_ball)
  have hp_diff : -(‖p‖ * (t * ε)) ≤ p (w - (x + t • h)) := neg_le.2
    ((neg_le_abs _).trans ((p.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg p))))
  have hp_w : p (w - x) = t * p h + p (w - (x + t • h)) := by
    rw [show w - x = t • h + (w - (x + t • h)) by abel, p.map_add, p.map_smul, smul_eq_mul]
  have hpe : ‖p‖ * ε ≤ η / 2 := by
    dsimp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg p]
  have hdh : δ * (‖h‖ + ε) ≤ η / 2 := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg h, hε.le]
  have hterm1 : ‖p‖ * (t * ε) ≤ t * (η / 2) :=
    (by ring : ‖p‖ * (t * ε) = t * (‖p‖ * ε)).trans_le (mul_le_mul_of_nonneg_left hpe ht₀.le)
  have hterm2 : δ * ‖w - x‖ ≤ t * (η / 2) :=
    (mul_le_mul_of_nonneg_left hw_norm hδ.le).trans
      ((by ring : δ * (t * (‖h‖ + ε)) = t * (δ * (‖h‖ + ε))).trans_le
        (mul_le_mul_of_nonneg_left hdh ht₀.le))
  linarith

/-- Sufficient condition for $F$-regularity at $x$: inclusion
$\partial f(x) \subseteq \partial_F f(x)$. -/
theorem IsFrechetRegularAt.of_clarkeRockafellarSubdiff_subset {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (h : clarkeRockafellarSubdiff f x ⊆ frechetSubdiff f x) : IsFrechetRegularAt f x :=
  Subset.antisymm (frechetSubdiff_subset_clarkeRockafellarSubdiff f x) h

/-- Every finite convex function continuous at $x$ is $F$-regular at $x$. -/
theorem IsFrechetRegularAt.of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x : E} (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : ContinuousAt h x) :
    IsFrechetRegularAt (fun z ↦ (h z : EReal)) x := by
  refine IsFrechetRegularAt.of_clarkeRockafellarSubdiff_subset ?_
  rw [clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn hh_conv hh_cont]
  exact subdifferential_subset_frechetSubdiff

/-- Every continuous finite convex function on $E$ is globally $F$-regular. -/
theorem IsFrechetRegular.of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h) :
    IsFrechetRegular (fun z ↦ (h z : EReal)) :=
  fun x ↦ IsFrechetRegularAt.of_convexOn hh_conv (hh_cont.continuousAt (x := x))

private lemma frechetSubdiff_const_mul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (f : E → EReal) (x : E) :
    frechetSubdiff (fun y ↦ (c : EReal) * f y) x = c • frechetSubdiff f x := by
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_frechetSubdiff_iff, mem_frechetSubdiff_iff]
  have hbot_iff : (c : EReal) * f x ≠ ⊥ ↔ f x ≠ ⊥ := by
    cases hfx : f x <;>
      simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
  have htop_iff : (c : EReal) * f x ≠ ⊤ ↔ f x ≠ ⊤ := by
    cases hfx : f x <;>
      simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]
  rcases eq_or_ne (f x) ⊥ with hbot | hbot; · rw [hbot_iff, hbot]; simp
  rcases eq_or_ne (f x) ⊤ with htop | htop; · rw [htop_iff, htop]; simp
  have htoReal : ((c : EReal) * f x).toReal = c * (f x).toReal := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul]; rfl
  simp only [hbot_iff, htop_iff, hbot, htop, ne_eq, not_false_eq_true, true_and, htoReal]
  refine ⟨fun hp ε hε ↦ ?_, fun hp ε hε ↦ ?_⟩
  · filter_upwards [hp (c * ε) (mul_pos hc hε)] with y hy
    have hlin : c * (f x).toReal + p (y - x) - c * ε * ‖y - x‖ =
        c * ((f x).toReal + (c⁻¹ • p) (y - x) - ε * ‖y - x‖) := by
      rw [smul_apply, smul_eq_mul]; field_simp [hc.ne']
    set rhs : ℝ := (f x).toReal + (c⁻¹ • p) (y - x) - ε * ‖y - x‖
    rw [hlin, EReal.coe_mul] at hy
    rw [← ereal_coe_pos_inv_mul_cancel hc (f y), ← ereal_coe_pos_inv_mul_cancel hc (rhs : EReal)]
    exact mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
  · filter_upwards [hp (ε / c) (div_pos hε hc)] with y hy
    have hlin : c * (f x).toReal + p (y - x) - ε * ‖y - x‖ =
        c * ((f x).toReal + (c⁻¹ • p) (y - x) - (ε / c) * ‖y - x‖) := by
      rw [smul_apply, smul_eq_mul]; field_simp [hc.ne']
    rw [hlin, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.2 hc.le)

/-- Positive scaling preserves $F$-regularity at $x$. -/
theorem IsFrechetRegularAt.const_mul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c : ℝ} {x : E} (hf : IsFrechetRegularAt f x) (hc : 0 < c) :
    IsFrechetRegularAt (fun y ↦ (c : EReal) * f y) x := by
  rw [isFrechetRegularAt_iff, frechetSubdiff_const_mul hc, clarkeRockafellarSubdiff_const_mul hc,
    isFrechetRegularAt_iff.1 hf]

private lemma frechetSubdiff_add_real_const {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (c : ℝ) (x : E) :
    frechetSubdiff (fun y ↦ f y + (c : EReal)) x = frechetSubdiff f x := by
  ext p; simpa using mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hasFDerivAt_const c x)

/-- Adding a finite real constant preserves $F$-regularity at $x$. -/
theorem IsFrechetRegularAt.add_real_const {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {c : ℝ} {x : E} (hf : IsFrechetRegularAt f x) :
    IsFrechetRegularAt (fun y ↦ f y + (c : EReal)) x := by
  rw [isFrechetRegularAt_iff, frechetSubdiff_add_real_const,
    clarkeRockafellarSubdiff_add_real_const, isFrechetRegularAt_iff.1 hf]

/-- Subtracting a finite real constant preserves $F$-regularity at $x$. -/
theorem IsFrechetRegularAt.sub_real_const {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {c : ℝ} {x : E} (hf : IsFrechetRegularAt f x) :
    IsFrechetRegularAt (fun y ↦ f y - (c : EReal)) x := by
  simpa [sub_eq_add_neg, EReal.coe_neg] using hf.add_real_const (c := -c)

end SubdifferentialAndRegularity

end VariationalAnalysis
