module

public import PaperLib.Analysis.InnerProductSpace.Kirszbraun
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Pasting Lipschitz Maps, AMLE Predicates, and Comparison with Cones

Foundational infrastructure for Lipschitz extensions and absolutely minimising Lipschitz extensions
(AMLEs) on metric, real normed, and real Hilbert spaces: restriction Lipschitz seminorm calculus and
a Kirszbraun bridge; pasting lemmas on real normed spaces; canonical AMLE and saturation predicates
with the Hilbert-space competitor equivalence; comparison with cones and (under standard Lean
axioms)
Perron existence
of real-valued AMLEs on arbitrary real normed spaces; and nontrivial witnesses on `ℝ`.

## Main declarations

* `Metric.isLipschitz_restrict_iff`, `Metric.IsLipschitz.restrict_mono`,
  `Metric.lipschitzSeminorm_restrict_le_iff`, `Metric.lipschitzSeminorm_restrict_mono`,
  `Metric.lipschitzSeminorm_restrict_congr`, `Metric.isLipschitz_restrict_closure`,
  `Metric.lipschitzSeminorm_restrict_closure_eq`, `Metric.lipschitzSeminorm_restrict_subsingleton`,
  `Metric.lipschitzSeminorm_restrict_eq_sSup`,
  `InnerProductSpace.exists_kirszbraun_extension_lipschitzSeminorm_eq`.
* `Metric.piecewiseOfDisjointOpen`, `Metric.lipschitzWith_piecewise_of_disjoint_open`,
  `Metric.lipschitzOnWith_closure_of_local_and_frontier`.
* `Metric.SatisfiesConeComparisonAbove`, `Metric.SatisfiesConeComparisonBelow`,
  `Metric.isAMLEOn_of_coneComparison`, `Metric.exists_isAMLEOn_real`.
  `Metric.satisfiesConeComparisonAbove_id_Ioo`, `Metric.satisfiesConeComparisonBelow_id_Ioo`,
  `Metric.not_satisfiesConeComparisonBelow_abs`, `Metric.not_satisfiesConeComparisonAbove_neg_abs`.

## References

* Alberto Domínguez Corella, Trí Minh Lê, *A note on absolutely minimal extensions in finite
  metric spaces*, arXiv:2601.09840 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped NNReal

namespace Metric

section RestrictionSeminorm

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Real-constant characterization of `Metric.IsLipschitz` on a set restriction. -/
theorem isLipschitz_restrict_iff {B : Set X} {f : X → Y} : IsLipschitz (B.domRestrict f) ↔
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ B, ∀ y ∈ B, dist (f x) (f y) ≤ L * dist x y :=
  isLipschitz_iff_exists_real.trans ⟨fun ⟨L, h0, h⟩ ↦ ⟨L, h0, fun x hx y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩⟩,
    fun ⟨L, h0, h⟩ ↦ ⟨L, h0, fun x y ↦ h x.val x.property y.val y.property⟩⟩

/-- Restricting a Lipschitz map on `B₂` to a subset `B₁ ⊆ B₂` preserves `Metric.IsLipschitz`. -/
theorem IsLipschitz.restrict_mono {B₁ B₂ : Set X} {f : X → Y} (hsub : B₁ ⊆ B₂)
    (hf : IsLipschitz (B₂.domRestrict f)) : IsLipschitz (B₁.domRestrict f) :=
  let ⟨L, h0, h⟩ := isLipschitz_restrict_iff.mp hf
  isLipschitz_restrict_iff.mpr ⟨L, h0, fun x hx y hy ↦ h x (hsub hx) y (hsub hy)⟩

/-- Order characterization of `Metric.lipschitzSeminorm` on a restriction `B.domRestrict f`. -/
theorem lipschitzSeminorm_restrict_le_iff {B : Set X} {f : X → Y}
    (hf : IsLipschitz (B.domRestrict f)) {L : ℝ} (hL : 0 ≤ L) :
    lipschitzSeminorm (B.domRestrict f) ≤ L ↔ ∀ x ∈ B, ∀ y ∈ B, dist (f x) (f y) ≤ L * dist x y :=
  (lipschitzSeminorm_le_iff hf hL).trans ⟨fun h x hx y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩,
    fun h x y ↦ h x.val x.property y.val y.property⟩

/-- Subset monotonicity of `Metric.lipschitzSeminorm` on set restrictions. -/
theorem lipschitzSeminorm_restrict_mono {B₁ B₂ : Set X} {f : X → Y} (hsub : B₁ ⊆ B₂)
    (hf : IsLipschitz (B₂.domRestrict f)) :
    lipschitzSeminorm (B₁.domRestrict f) ≤ lipschitzSeminorm (B₂.domRestrict f) :=
  lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg _) fun x y ↦
    dist_le_lipschitzSeminorm_mul_dist hf ⟨x.val, hsub x.property⟩ ⟨y.val, hsub y.property⟩

/-- Congruence of `Metric.lipschitzSeminorm (B.domRestrict ·)` under `Set.EqOn`. -/
theorem lipschitzSeminorm_restrict_congr {B : Set X} {f g : X → Y} (h : EqOn f g B) :
    lipschitzSeminorm (B.domRestrict f) = lipschitzSeminorm (B.domRestrict g) :=
  lipschitzSeminorm_congr fun x ↦ h x.property

private lemma dist_le_mul_closure_of_continuousOn {B : Set X} {f : X → Y} {L : ℝ}
    (hcont : ContinuousOn f (closure B)) (hB : ∀ x ∈ B, ∀ y ∈ B, dist (f x) (f y) ≤ L * dist x y)
    {x y : X} (hx : x ∈ closure B) (hy : y ∈ closure B) : dist (f x) (f y) ≤ L * dist x y := by
  obtain ⟨a, haB, ha⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨b, hbB, hb⟩ := mem_closure_iff_seq_limit.mp hy
  have hlim : ∀ {z : X} {u : ℕ → X}, z ∈ closure B → (∀ n, u n ∈ B) →
      Tendsto u atTop (𝓝 z) → Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f z)) := fun hz hu hut ↦
    (hcont _ hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hut
      (Eventually.of_forall fun n ↦ subset_closure (hu n)))
  exact le_of_tendsto_of_tendsto' ((hlim hx haB ha).dist (hlim hy hbB hb))
    ((ha.dist hb).const_mul L) fun n ↦ hB (a n) (haB n) (b n) (hbB n)

/-- Continuity on `closure B` lifts `Metric.IsLipschitz` from `B` to `closure B`. -/
theorem isLipschitz_restrict_closure {B : Set X} {f : X → Y}
    (hcont : ContinuousOn f (closure B)) (hf : IsLipschitz (B.domRestrict f)) :
    IsLipschitz ((closure B).domRestrict f) :=
  isLipschitz_restrict_iff.mpr ⟨lipschitzSeminorm (B.domRestrict f), lipschitzSeminorm_nonneg _,
    fun _ hx _ hy ↦ dist_le_mul_closure_of_continuousOn hcont
      ((lipschitzSeminorm_restrict_le_iff hf (lipschitzSeminorm_nonneg _)).mp le_rfl) hx hy⟩

/-- Continuity on `closure B` preserves `Metric.lipschitzSeminorm` on `closure B`. -/
theorem lipschitzSeminorm_restrict_closure_eq {B : Set X} {f : X → Y}
    (hcont : ContinuousOn f (closure B)) (hf : IsLipschitz (B.domRestrict f)) :
    lipschitzSeminorm ((closure B).domRestrict f) = lipschitzSeminorm (B.domRestrict f) := by
  have hcl := isLipschitz_restrict_closure hcont hf
  exact le_antisymm ((lipschitzSeminorm_restrict_le_iff hcl (lipschitzSeminorm_nonneg _)).mpr
    fun _ hx _ hy ↦ dist_le_mul_closure_of_continuousOn hcont
      ((lipschitzSeminorm_restrict_le_iff hf (lipschitzSeminorm_nonneg _)).mp le_rfl) hx hy)
    (lipschitzSeminorm_restrict_mono subset_closure hcl)

/-- On any subsingleton subset `B`, `Metric.lipschitzSeminorm (B.domRestrict f) = 0`. -/
@[simp]
theorem lipschitzSeminorm_restrict_subsingleton {B : Set X} (hB : B.Subsingleton) (f : X → Y) :
    lipschitzSeminorm (B.domRestrict f) = 0 :=
  le_antisymm (lipschitzSeminorm_le_of_forall le_rfl fun x y ↦ by
    rw [Subtype.ext (hB x.property y.property)]; simp) (lipschitzSeminorm_nonneg _)

/-- On a metric space, the Lipschitz seminorm of a Lipschitz restriction `B.domRestrict f` equals
the supremum of all difference quotients `dist (f x) (f y) / dist x y` over distinct `x, y ∈ B`. -/
theorem lipschitzSeminorm_restrict_eq_sSup {M : Type*} [MetricSpace M] {B : Set M} {f : M → Y}
    (hf : IsLipschitz (B.domRestrict f)) : lipschitzSeminorm (B.domRestrict f) =
      sSup {r : ℝ | ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ r = dist (f x) (f y) / dist x y} := by
  let S : Set ℝ := {r : ℝ | ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ r = dist (f x) (f y) / dist x y}
  change lipschitzSeminorm (B.domRestrict f) = sSup S
  by_cases hsub : B.Subsingleton
  · have hS : S = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨x, hx, y, hy, hne, _⟩ ↦ hne (hsub hx hy)
    rw [lipschitzSeminorm_restrict_subsingleton hsub, hS, Real.sSup_empty]
  · obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := Set.not_subsingleton_iff.mp hsub
    have hSbdd : ∀ r ∈ S, r ≤ lipschitzSeminorm (B.domRestrict f) := by
      rintro _ ⟨x, hx, y, hy, hne, rfl⟩
      exact (div_le_iff₀ (dist_pos.mpr hne)).mpr
        (dist_le_lipschitzSeminorm_mul_dist hf ⟨x, hx⟩ ⟨y, hy⟩)
    have hS0 : 0 ≤ sSup S := Real.sSup_nonneg fun r ⟨_, _, _, _, _, hr⟩ ↦ by rw [hr]; positivity
    refine le_antisymm ((lipschitzSeminorm_restrict_le_iff hf hS0).mpr fun x hx y hy ↦ ?_)
      (csSup_le ⟨_, x₀, hx₀, y₀, hy₀, hne₀, rfl⟩ hSbdd)
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (le_csSup ⟨_, hSbdd⟩ ⟨x, hx, y, hy, hxy, rfl⟩)

end RestrictionSeminorm

end Metric

namespace InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Seminorm-preserving Kirszbraun extension theorem: every Lipschitz map `f` on `A ⊆ X` into a real
Hilbert space `Y` extends to a globally Lipschitz map `g : X → Y` agreeing with `f` on `A` with
`lipschitzSeminorm g = lipschitzSeminorm (A.domRestrict f)`. -/
theorem exists_kirszbraun_extension_lipschitzSeminorm_eq {A : Set X} {f : X → Y}
    (hf : Metric.IsLipschitz (A.domRestrict f)) : ∃ g : X → Y, Metric.IsLipschitz g ∧
      Metric.lipschitzSeminorm g = Metric.lipschitzSeminorm (A.domRestrict f) ∧ EqOn g f A := by
  let K : ℝ≥0 := ⟨Metric.lipschitzSeminorm (A.domRestrict f), Metric.lipschitzSeminorm_nonneg _⟩
  obtain ⟨g, hg_lip, hg_eq⟩ := (LipschitzOnWith.of_dist_le_mul (K := K) fun x hx y hy ↦
    Metric.dist_le_lipschitzSeminorm_mul_dist hf ⟨x, hx⟩ ⟨y, hy⟩).exists_kirszbraun_extension
  exact ⟨g, hg_lip.isLipschitz, le_antisymm (Metric.lipschitzSeminorm_le_coe hg_lip)
    (Metric.lipschitzSeminorm_restrict_congr hg_eq ▸
      Metric.lipschitzSeminorm_restrict_le hg_lip.isLipschitz A), hg_eq⟩

end InnerProductSpace

namespace Metric

section Pasting

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]

private lemma dist_affineSegment_eq (x y : X) {s t : ℝ} (hst : s ≤ t) :
    dist ((1 - s) • x + s • y) ((1 - t) • x + t • y) = (t - s) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, show ((1 - s) • x + s • y) - ((1 - t) • x + t • y) =
    (t - s) • (x - y) by module, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst)]

private lemma tendsto_sub_div_nat_add_two (t : ℝ) :
    Tendsto (fun n : ℕ ↦ t - t / ((n : ℝ) + 2)) atTop (𝓝 t) := by
  have h1 := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := t)).sub (h1.const_mul t)

private lemma exists_segment_exit_frontier {U : Set X} (hU : IsOpen U) {x y : X}
    (hx : x ∈ U) (hy : y ∉ U) : ∃ t ∈ Ioc (0 : ℝ) 1, ((1 - t) • x + t • y) ∈ frontier U ∧
      ∀ s ∈ Ico (0 : ℝ) t, ((1 - s) • x + s • y) ∈ U := by
  let γ : ℝ → X := fun t ↦ (1 - t) • x + t • y
  have hγ : Continuous γ := by dsimp only [γ]; fun_prop
  let S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Uᶜ
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t : ℝ := sInf S
  have htS : t ∈ S := (isClosed_Icc.inter (hU.isClosed_compl.preimage hγ)).csInf_mem hS_ne hS_bdd
  have ht_pos : 0 < t := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) 0 (by simpa [γ] using hx)
    refine lt_of_lt_of_le (lt_min hδ zero_lt_one) (le_csInf hS_ne fun r hr ↦ ?_)
    by_contra hlt; push Not at hlt
    exact hr.2 (hball (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1.1]
      exact lt_of_lt_of_le hlt (min_le_left _ _)))
  have hlt_in : ∀ s ∈ Ico (0 : ℝ) t, γ s ∈ U := fun s hs ↦ by
    by_contra hnot; exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htS.1.2⟩, hnot⟩) hs.2
  have ht_cl : γ t ∈ closure U := mem_closure_iff_seq_limit.mpr
    ⟨fun n ↦ γ (t - t / ((n : ℝ) + 2)), fun n ↦ hlt_in _
      ⟨sub_nonneg.mpr (div_le_self ht_pos.le (by linarith)),
        sub_lt_self t (div_pos ht_pos (by positivity))⟩,
      (hγ.tendsto t).comp (tendsto_sub_div_nat_add_two t)⟩
  exact ⟨t, ⟨ht_pos, htS.1.2⟩, by rw [frontier, hU.interior_eq]; exact ⟨ht_cl, htS.2⟩, hlt_in⟩

private lemma exists_frontier_between {U : Set X} (hU : IsOpen U) {x y : X}
    (hx : x ∈ U) (hy : y ∉ U) : ∃ p ∈ frontier U, dist x p + dist p y = dist x y := by
  obtain ⟨t, ht, hfront, -⟩ := exists_segment_exit_frontier hU hx hy
  refine ⟨(1 - t) • x + t • y, hfront, ?_⟩
  rw [show dist x ((1 - t) • x + t • y) = t * dist x y by
        simpa using dist_affineSegment_eq x y ht.1.le,
    show dist ((1 - t) • x + t • y) y = (1 - t) * dist x y by
        simpa using dist_affineSegment_eq x y ht.2]; ring

/-- Piecewise map equal to `v_i i` on `U i` and to `v` outside `⋃ i, U i`. -/
noncomputable def piecewiseOfDisjointOpen {α β ι : Type*} (U : ι → Set α) (v_i : ι → α → β)
    (v : α → β) (x : α) : β := by
  classical exact if h : ∃ i, x ∈ U i then v_i h.choose x else v x

lemma piecewiseOfDisjointOpen_def {α β ι : Type*} (U : ι → Set α) (v_i : ι → α → β) (v : α → β) :
    piecewiseOfDisjointOpen U v_i v = fun x ↦
      @dite _ (∃ i, x ∈ U i) (Classical.propDecidable _) (fun h ↦ v_i h.choose x) (fun _ ↦ v x) :=
  rfl

/-- Evaluation of `Metric.piecewiseOfDisjointOpen` on `U i` for pairwise disjoint sets `U`. -/
theorem piecewiseOfDisjointOpen_apply_of_mem {α β ι : Type*} {U : ι → Set α}
    (hU_disj : Pairwise (Disjoint on U)) (v_i : ι → α → β) (v : α → β) {i : ι} {x : α}
    (hx : x ∈ U i) : piecewiseOfDisjointOpen U v_i v x = v_i i x := by
  classical
  have hex : ∃ j, x ∈ U j := ⟨i, hx⟩
  simp only [piecewiseOfDisjointOpen, hex, ↓reduceDIte]
  rw [show hex.choose = i by
    by_contra hne; exact Set.disjoint_left.mp (hU_disj hne) hex.choose_spec hx]

@[simp, grind =]
theorem piecewiseOfDisjointOpen_apply_of_not_mem {α β ι : Type*} {U : ι → Set α}
    (v_i : ι → α → β) (v : α → β) {x : α} (hx : ∀ i, x ∉ U i) :
    piecewiseOfDisjointOpen U v_i v x = v x := by
  classical simp only [piecewiseOfDisjointOpen, not_exists.mpr hx, ↓reduceDIte]

/-- Agreement of `Metric.piecewiseOfDisjointOpen` with `v_i i` on `U i`. -/
theorem piecewiseOfDisjointOpen_eqOn_mem {α β ι : Type*} {U : ι → Set α}
    (hU_disj : Pairwise (Disjoint on U)) (v_i : ι → α → β) (v : α → β) (i : ι) :
    EqOn (piecewiseOfDisjointOpen U v_i v) (v_i i) (U i) :=
  fun _ hx ↦ piecewiseOfDisjointOpen_apply_of_mem hU_disj v_i v hx

/-- Agreement of `Metric.piecewiseOfDisjointOpen` with `v` outside `⋃ i, U i`. -/
theorem piecewiseOfDisjointOpen_eqOn_compl {α β ι : Type*} (U : ι → Set α)
    (v_i : ι → α → β) (v : α → β) : EqOn (piecewiseOfDisjointOpen U v_i v) v (⋃ i, U i)ᶜ :=
  fun _ hx ↦ piecewiseOfDisjointOpen_apply_of_not_mem v_i v fun i hi ↦ hx (mem_iUnion.mpr ⟨i, hi⟩)

private lemma exists_piecewise_exit_bound {ι : Type*} {L : ℝ≥0} {v : X → Y}
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_disj : Pairwise (Disjoint on U))
    {v_i : ι → X → Y} (hv_i : ∀ i, LipschitzOnWith L (v_i i) (closure (U i)))
    (hbdry : ∀ i, EqOn (v_i i) v (frontier (U i))) {a b : X}
    (hsame : ¬ ∃ i, a ∈ U i ∧ b ∈ U i) : ∃ t ∈ Icc (0 : ℝ) 1,
      dist (piecewiseOfDisjointOpen U v_i v a) (v ((1 - t) • a + t • b)) ≤ L * (t * dist a b) ∧
      (t = 0 ∨ ∃ i, a ∈ U i ∧ ∀ s ∈ Ico (0 : ℝ) t, (1 - s) • a + s • b ∈ U i) := by
  by_cases ha : ∃ i, a ∈ U i
  · obtain ⟨i, hai⟩ := ha
    obtain ⟨t, ht, hfront, hin⟩ :=
      exists_segment_exit_frontier (hU_open i) hai fun hb ↦ hsame ⟨i, hai, hb⟩
    refine ⟨t, ⟨ht.1.le, ht.2⟩, ?_, Or.inr ⟨i, hai, hin⟩⟩
    rw [piecewiseOfDisjointOpen_apply_of_mem hU_disj v_i v hai, ← hbdry i hfront,
      ← show dist a ((1 - t) • a + t • b) = t * dist a b by
        simpa using dist_affineSegment_eq a b ht.1.le]
    exact (hv_i i).dist_le_mul a (subset_closure hai) _ (frontier_subset_closure hfront)
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩,
      by rw [piecewiseOfDisjointOpen_apply_of_not_mem v_i v (not_exists.mp ha)]; simp, Or.inl rfl⟩

/-- **Pasting Lipschitz maps across pairwise disjoint open sets**: given `v : X → Y` globally
`L`-Lipschitz on a real normed space `X`, pairwise disjoint open sets `U : ι → Set X`, and maps
`v_i i` that are `L`-Lipschitz on `closure (U i)` and agree with `v` on `frontier (U i)`, the
pasted map `Metric.piecewiseOfDisjointOpen U v_i v` is `L`-Lipschitz on `X`. -/
theorem lipschitzWith_piecewise_of_disjoint_open {ι : Type*} {L : ℝ≥0} {v : X → Y}
    (hv : LipschitzWith L v) {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_disj : Pairwise (Disjoint on U)) {v_i : ι → X → Y}
    (hv_i : ∀ i, LipschitzOnWith L (v_i i) (closure (U i)))
    (hbdry : ∀ i, EqOn (v_i i) v (frontier (U i))) :
    LipschitzWith L (piecewiseOfDisjointOpen U v_i v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hsame : ∃ i, x ∈ U i ∧ y ∈ U i
  · obtain ⟨i, hxi, hyi⟩ := hsame
    rw [piecewiseOfDisjointOpen_apply_of_mem hU_disj v_i v hxi,
      piecewiseOfDisjointOpen_apply_of_mem hU_disj v_i v hyi]
    exact (hv_i i).dist_le_mul x (subset_closure hxi) y (subset_closure hyi)
  obtain ⟨t₁, ht₁, hL₁, hcase₁⟩ := exists_piecewise_exit_bound hU_open hU_disj hv_i hbdry hsame
  obtain ⟨r, hr, hL₂, hcase₂⟩ := exists_piecewise_exit_bound hU_open hU_disj hv_i hbdry
    (a := y) (b := x) fun ⟨i, hyi, hxi⟩ ↦ hsame ⟨i, hxi, hyi⟩
  let t₂ : ℝ := 1 - r
  have hpt : (1 - r) • y + r • x = (1 - t₂) • x + t₂ • y := by
    dsimp only [t₂]; rw [sub_sub_cancel, add_comm]
  have ht₁₂ : t₁ ≤ t₂ := by
    rcases hcase₁ with rfl | ⟨i, hxi, hini⟩; · dsimp only [t₂]; linarith [hr.2]
    rcases hcase₂ with rfl | ⟨j, hyj, hinj⟩; · dsimp only [t₂]; linarith [ht₁.2]
    have hij : i ≠ j := by rintro rfl; exact hsame ⟨i, hxi, hyj⟩
    by_contra hgt; push Not at hgt
    let m : ℝ := (t₂ + t₁) / 2
    have hm₂ : (1 - (1 - m)) • y + (1 - m) • x = (1 - m) • x + m • y := by
      rw [sub_sub_cancel, add_comm]
    exact Set.disjoint_left.mp (hU_disj hij)
      (hini m ⟨by dsimp only [m, t₂]; linarith [hr.2], by dsimp only [m]; linarith⟩)
      (hm₂ ▸ hinj (1 - m) ⟨by dsimp only [m]; linarith [ht₁.2], by dsimp only [m, t₂]; linarith⟩)
  have hmid : dist (v ((1 - t₁) • x + t₁ • y)) (v ((1 - t₂) • x + t₂ • y)) ≤
      L * ((t₂ - t₁) * dist x y) := dist_affineSegment_eq x y ht₁₂ ▸ hv.dist_le_mul _ _
  have hL₂' : dist (v ((1 - t₂) • x + t₂ • y)) (piecewiseOfDisjointOpen U v_i v y) ≤
      L * ((1 - t₂) * dist x y) := by
    rw [← hpt, dist_comm, show 1 - t₂ = r by dsimp only [t₂]; ring, dist_comm x y]; exact hL₂
  calc dist (piecewiseOfDisjointOpen U v_i v x) (piecewiseOfDisjointOpen U v_i v y)
      ≤ dist (piecewiseOfDisjointOpen U v_i v x) (v ((1 - t₁) • x + t₁ • y)) +
          (dist (v ((1 - t₁) • x + t₁ • y)) (v ((1 - t₂) • x + t₂ • y)) +
            dist (v ((1 - t₂) • x + t₂ • y)) (piecewiseOfDisjointOpen U v_i v y)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ L * (t₁ * dist x y) + (L * ((t₂ - t₁) * dist x y) + L * ((1 - t₂) * dist x y)) :=
        add_le_add hL₁ (add_le_add hmid hL₂')
    _ = L * dist x y := by ring

private lemma dist_le_mul_of_segment_subset {V : Set X} {w : X → Y} {L : ℝ≥0}
    (hw_cont : ContinuousOn w (closure V))
    (hloc : ∀ x ∈ V, ∃ N ∈ 𝓝 x, N ⊆ V ∧ LipschitzOnWith L w N)
    {a b : X} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ V) :
    dist (w a) (w b) ≤ L * dist a b := by
  let γ : ℝ → X := fun t ↦ (1 - t) • a + t • b
  have hγ : Continuous γ := by dsimp only [γ]; fun_prop
  have hwγ : ContinuousOn (w ∘ γ) (Icc (0 : ℝ) 1) :=
    hw_cont.comp hγ.continuousOn fun t ht ↦ subset_closure (hseg t ht)
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (w (γ 0)) (w (γ t)) ≤ L * (t * dist a b)}
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hA_closed : IsClosed A := by
    have hcont : ContinuousOn (fun t : ℝ ↦ dist (w (γ 0)) (w (γ t)) - L * (t * dist a b))
        (Icc (0 : ℝ) 1) :=
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hwγ)).sub (by fun_prop)
    rw [show A = Icc (0 : ℝ) 1 ∩
        (fun t : ℝ ↦ dist (w (γ 0)) (w (γ t)) - L * (t * dist a b)) ⁻¹' Iic 0 by
      ext t; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s : ℝ := sSup A
  have hsA : s ∈ A := hA_closed.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hA_bdd
  have hs_eq_one : s = 1 := by
    by_contra hne
    obtain ⟨N, hN_nhds, -, hN_lip⟩ := hloc (γ s) (hseg s hsA.1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hγ.continuousAt.preimage_mem_nhds hN_nhds)
    let t : ℝ := min 1 (s + δ / 2)
    have hst : s < t := lt_min (lt_of_le_of_ne hsA.1.2 hne) (by linarith)
    have hstep : dist (w (γ s)) (w (γ t)) ≤ L * ((t - s) * dist a b) :=
      dist_affineSegment_eq a b hst.le ▸ hN_lip.dist_le_mul (γ s) (mem_of_mem_nhds hN_nhds) (γ t)
        (hball (by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
                   linarith [min_le_right (1 : ℝ) (s + δ / 2)]))
    exact not_lt_of_ge (le_csSup hA_bdd ⟨⟨hsA.1.1.trans hst.le, min_le_left _ _⟩,
      (dist_triangle _ _ _).trans ((add_le_add hsA.2 hstep).trans_eq (by ring))⟩) hst
  have h1A : (1 : ℝ) ∈ A := hs_eq_one ▸ hsA; simpa [A, γ] using h1A.2

private lemma exists_frontier_exit_dist_le {V : Set X} (hV : IsOpen V) {w : X → Y} {L : ℝ≥0}
    (hw_cont : ContinuousOn w (closure V))
    (hloc : ∀ x ∈ V, ∃ N ∈ 𝓝 x, N ⊆ V ∧ LipschitzOnWith L w N)
    {x z : X} (hx : x ∈ V) (hz : z ∉ V) :
    ∃ p ∈ frontier V, dist (w x) (w p) ≤ L * dist x p ∧ dist x p + dist p z = dist x z := by
  let γ : ℝ → X := fun t ↦ (1 - t) • x + t • z
  have hγ : Continuous γ := by dsimp only [γ]; fun_prop
  obtain ⟨t, ht, hfront, hin⟩ := exists_segment_exit_frontier hV hx hz
  let seq : ℕ → ℝ := fun n ↦ t - t / ((n : ℝ) + 2)
  have hseq_tend : Tendsto seq atTop (𝓝 t) := tendsto_sub_div_nat_add_two t
  have hseq_in : ∀ n, seq n ∈ Ico (0 : ℝ) t := fun n ↦
    ⟨sub_nonneg.mpr (div_le_self ht.1.le (by linarith)),
      sub_lt_self t (div_pos ht.1 (by positivity))⟩
  have hwt : Tendsto (fun n ↦ w (γ (seq n))) atTop (𝓝 (w (γ t))) :=
    (hw_cont (γ t) (frontier_subset_closure hfront)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((hγ.tendsto t).comp hseq_tend)
        (Eventually.of_forall fun n ↦ subset_closure (hin (seq n) (hseq_in n))))
  have hbd : dist (w x) (w (γ t)) ≤ L * (t * dist x z) :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hwt)
      ((hseq_tend.mul_const (dist x z)).const_mul (L : ℝ)) fun n ↦ by
        rw [← show dist x (γ (seq n)) = seq n * dist x z by
          simpa [γ] using dist_affineSegment_eq x z (hseq_in n).1]
        exact dist_le_mul_of_segment_subset hw_cont hloc fun u hu ↦ by
          rw [show (1 - u) • x + u • γ (seq n) = γ (u * seq n) by dsimp only [γ]; module]
          exact hin _ ⟨mul_nonneg hu.1 (hseq_in n).1,
            (mul_le_of_le_one_left (hseq_in n).1 hu.2).trans_lt (hseq_in n).2⟩
  have hdxp : dist x (γ t) = t * dist x z := by simpa [γ] using dist_affineSegment_eq x z ht.1.le
  have hdpz : dist (γ t) z = (1 - t) * dist x z := by simpa [γ] using dist_affineSegment_eq x z ht.2
  exact ⟨γ t, hfront, hdxp.symm ▸ hbd, by rw [hdxp, hdpz]; ring⟩

/-- **Local-and-frontier Lipschitz gluing on an open set**: if `V` is an open subset of a real
normed space `X`, `w : X → Y` is continuous on `closure V`, locally `L`-Lipschitz at every point of
`V`, and `L`-Lipschitz on `frontier V`, then `w` is `L`-Lipschitz on `closure V`. -/
theorem lipschitzOnWith_closure_of_local_and_frontier {V : Set X} (hV : IsOpen V) {w : X → Y}
    {L : ℝ≥0} (hw_cont : ContinuousOn w (closure V))
    (hloc : ∀ x ∈ V, ∃ N ∈ 𝓝 x, N ⊆ V ∧ LipschitzOnWith L w N)
    (hfront : LipschitzOnWith L w (frontier V)) : LipschitzOnWith L w (closure V) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
    dist_le_mul_closure_of_continuousOn hw_cont (fun x hx y hy ↦ ?_) hx hy
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ V
  · exact dist_le_mul_of_segment_subset hw_cont hloc hall
  · push Not at hall; obtain ⟨t₀, ht₀, hz⟩ := hall
    let z : X := (1 - t₀) • x + t₀ • y
    obtain ⟨p₁, hp₁, hwxp₁, hd₁⟩ := exists_frontier_exit_dist_le hV hw_cont hloc hx hz
    obtain ⟨p₂, hp₂, hwyp₂, hd₂⟩ := exists_frontier_exit_dist_le hV hw_cont hloc hy hz
    have hdxz : dist x z = t₀ * dist x y := by simpa [z] using dist_affineSegment_eq x y ht₀.1
    have hdzy : dist z y = (1 - t₀) * dist x y := by simpa [z] using dist_affineSegment_eq x y ht₀.2
    have hsum : dist x p₁ + dist p₁ p₂ + dist p₂ y ≤ dist x y := by
      have htri : dist p₁ p₂ ≤ dist p₁ z + dist p₂ z := by
        rw [dist_comm p₂ z]; exact dist_triangle _ _ _
      rw [dist_comm p₂ y]; rw [dist_comm z y] at hdzy; linarith
    calc dist (w x) (w y)
        ≤ dist (w x) (w p₁) + (dist (w p₁) (w p₂) + dist (w p₂) (w y)) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ L * dist x p₁ + (L * dist p₁ p₂ + L * dist p₂ y) := by
          rw [dist_comm (w p₂) (w y), dist_comm p₂ y]
          exact add_le_add hwxp₁ (add_le_add (hfront.dist_le_mul p₁ hp₁ p₂ hp₂) hwyp₂)
      _ = L * (dist x p₁ + dist p₁ p₂ + dist p₂ y) := by ring
      _ ≤ L * dist x y := mul_le_mul_of_nonneg_left hsum L.coe_nonneg

end Pasting

section AMLEPredicates

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Optimal Lipschitz extension of `u` from `A`. -/
def IsOptimalExtensionOn (u : X → Y) (A : Set X) (u' : X → Y) : Prop :=
  EqOn u' u A ∧ IsLipschitz u' ∧ lipschitzSeminorm u' = lipschitzSeminorm (A.domRestrict u)

lemma isOptimalExtensionOn_def (u : X → Y) (A : Set X) (u' : X → Y) : IsOptimalExtensionOn u A u' =
    (EqOn u' u A ∧ IsLipschitz u' ∧ lipschitzSeminorm u' = lipschitzSeminorm (A.domRestrict u)) :=
  rfl

@[simp, grind =]
lemma isOptimalExtensionOn_iff {u : X → Y} {A : Set X} {u' : X → Y} : IsOptimalExtensionOn u A u' ↔
    EqOn u' u A ∧ IsLipschitz u' ∧ lipschitzSeminorm u' = lipschitzSeminorm (A.domRestrict u) :=
  Iff.rfl

/-- Absolutely minimising Lipschitz extension (AMLE) of `u` from `A`. -/
def IsAMLEOn (u : X → Y) (A : Set X) (u' : X → Y) : Prop :=
  IsOptimalExtensionOn u A u' ∧ ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ Aᶜ →
    lipschitzSeminorm (V.domRestrict u') = lipschitzSeminorm ((frontier V).domRestrict u')

lemma isAMLEOn_def (u : X → Y) (A : Set X) (u' : X → Y) : IsAMLEOn u A u' =
    (IsOptimalExtensionOn u A u' ∧ ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ Aᶜ →
      lipschitzSeminorm (V.domRestrict u') = lipschitzSeminorm ((frontier V).domRestrict u')) := rfl

@[simp, grind =]
lemma isAMLEOn_iff {u : X → Y} {A : Set X} {u' : X → Y} : IsAMLEOn u A u' ↔
    (EqOn u' u A ∧ IsLipschitz u' ∧ lipschitzSeminorm u' = lipschitzSeminorm (A.domRestrict u)) ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ Aᶜ →
        lipschitzSeminorm (V.domRestrict u') = lipschitzSeminorm ((frontier V).domRestrict u') :=
  Iff.rfl

/-- Absolutely minimising Lipschitz extension on a domain `Ω` for boundary datum `u`. -/
def IsAMLEOnDomain (u : X → Y) (Ω : Set X) (u' : X → Y) : Prop :=
  EqOn u' u (frontier Ω) ∧ IsLipschitz ((closure Ω).domRestrict u') ∧
    lipschitzSeminorm ((closure Ω).domRestrict u') = lipschitzSeminorm ((frontier Ω).domRestrict u)
    ∧ ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ Ω →
      lipschitzSeminorm (V.domRestrict u') = lipschitzSeminorm ((frontier V).domRestrict u')

lemma isAMLEOnDomain_def (u : X → Y) (Ω : Set X) (u' : X → Y) : IsAMLEOnDomain u Ω u' =
    (EqOn u' u (frontier Ω) ∧ IsLipschitz ((closure Ω).domRestrict u') ∧
      lipschitzSeminorm ((closure Ω).domRestrict u') =
        lipschitzSeminorm ((frontier Ω).domRestrict u) ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ Ω →
        lipschitzSeminorm (V.domRestrict u') = lipschitzSeminorm ((frontier V).domRestrict u')) :=
  rfl

@[simp, grind =]
lemma isAMLEOnDomain_iff {u : X → Y} {Ω : Set X} {u' : X → Y} : IsAMLEOnDomain u Ω u' ↔
    EqOn u' u (frontier Ω) ∧ IsLipschitz ((closure Ω).domRestrict u') ∧
      lipschitzSeminorm ((closure Ω).domRestrict u') =
        lipschitzSeminorm ((frontier Ω).domRestrict u) ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ Ω →
        lipschitzSeminorm (V.domRestrict u') = lipschitzSeminorm ((frontier V).domRestrict u') :=
  Iff.rfl

end AMLEPredicates

end Metric

namespace InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Competitor characterization of AMLEs in Hilbert spaces**: `Metric.IsAMLEOn u A u'` holds iff
`u'` is an optimal extension of `u` from `A` and no globally Lipschitz competitor agreeing with `u'`
outside a nonempty open `V ⊆ Aᶜ` has smaller Lipschitz seminorm on `V`. -/
theorem isAMLEOn_iff_competitor {u u' : X → Y} {A : Set X} :
    Metric.IsAMLEOn u A u' ↔ Metric.IsOptimalExtensionOn u A u' ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ Aᶜ → ∀ v : X → Y, Metric.IsLipschitz v →
        EqOn v u' Vᶜ → Metric.lipschitzSeminorm (V.domRestrict u') ≤
          Metric.lipschitzSeminorm (V.domRestrict v) := by
  refine ⟨fun ⟨hopt, hamle⟩ ↦ ⟨hopt, fun V hV_open hV_ne hV_sub v hv hv_eq ↦ ?_⟩,
    fun ⟨hopt, hcomp⟩ ↦ ⟨hopt, fun V hV_open hV_ne hV_sub ↦ ?_⟩⟩
  · rw [hamle V hV_open hV_ne hV_sub, ← Metric.lipschitzSeminorm_restrict_congr
      (hv_eq.mono (by rw [frontier, hV_open.interior_eq]; exact sdiff_subset_compl _ _)),
      ← Metric.lipschitzSeminorm_restrict_closure_eq hv.continuous.continuousOn (hv.restrict V)]
    exact Metric.lipschitzSeminorm_restrict_mono frontier_subset_closure (hv.restrict (closure V))
  · have hu' : Metric.IsLipschitz u' := hopt.2.1
    refine le_antisymm ?_ (Metric.lipschitzSeminorm_restrict_closure_eq
      hu'.continuous.continuousOn (hu'.restrict V) ▸
      Metric.lipschitzSeminorm_restrict_mono frontier_subset_closure (hu'.restrict _))
    obtain ⟨g, hg_lip, hg_semi, hg_eq⟩ :=
      exists_kirszbraun_extension_lipschitzSeminorm_eq (hu'.restrict (frontier V))
    let L₀ : ℝ≥0 := ⟨Metric.lipschitzSeminorm u', Metric.lipschitzSeminorm_nonneg u'⟩
    have hg_on : LipschitzOnWith L₀ g (closure V) :=
      (hg_lip.lipschitzWith_lipschitzSeminorm.weaken (NNReal.mk_le_mk.mpr
        (hg_semi ▸ Metric.lipschitzSeminorm_restrict_le hu' (frontier V)))).lipschitzOnWith
    let v : X → Y := Metric.piecewiseOfDisjointOpen (fun _ : Unit ↦ V) (fun _ ↦ g) u'
    have hv_lip : LipschitzWith L₀ v :=
      Metric.lipschitzWith_piecewise_of_disjoint_open hu'.lipschitzWith_lipschitzSeminorm
        (fun _ ↦ hV_open) (fun _ _ h ↦ (h rfl).elim) (fun _ ↦ hg_on) (fun _ ↦ hg_eq)
    have hv_compl : EqOn v u' Vᶜ := by
      simpa [v, iUnion_const] using Metric.piecewiseOfDisjointOpen_eqOn_compl
        (fun _ : Unit ↦ V) (fun _ ↦ g) u'
    calc Metric.lipschitzSeminorm (V.domRestrict u')
        ≤ Metric.lipschitzSeminorm (V.domRestrict v) :=
          hcomp V hV_open hV_ne hV_sub v hv_lip.isLipschitz hv_compl
      _ = Metric.lipschitzSeminorm (V.domRestrict g) := Metric.lipschitzSeminorm_restrict_congr
          (Metric.piecewiseOfDisjointOpen_eqOn_mem (fun _ _ h ↦ (h rfl).elim) (fun _ ↦ g) u' ())
      _ ≤ Metric.lipschitzSeminorm g := Metric.lipschitzSeminorm_restrict_le hg_lip V
      _ = Metric.lipschitzSeminorm ((frontier V).domRestrict u') := hg_semi

end InnerProductSpace

namespace Metric

section ConeComparison

variable {X : Type*}

section Definitions

variable [PseudoMetricSpace X]

/-- Comparison with cones from above on `U : Set X`. -/
def SatisfiesConeComparisonAbove (U : Set X) (w : X → ℝ) : Prop :=
  ∀ V : Set X, IsOpen V → V ⊆ U → ∀ z ∉ V, ∀ a b : ℝ, 0 ≤ b →
    (∀ x ∈ frontier V, w x ≤ a + b * dist x z) → ∀ x ∈ V, w x ≤ a + b * dist x z

lemma satisfiesConeComparisonAbove_def (U : Set X) (w : X → ℝ) : SatisfiesConeComparisonAbove U w =
    (∀ V : Set X, IsOpen V → V ⊆ U → ∀ z ∉ V, ∀ a b : ℝ, 0 ≤ b →
      (∀ x ∈ frontier V, w x ≤ a + b * dist x z) → ∀ x ∈ V, w x ≤ a + b * dist x z) := rfl

@[simp, grind =]
lemma satisfiesConeComparisonAbove_iff {U : Set X} {w : X → ℝ} : SatisfiesConeComparisonAbove U w ↔
    ∀ V : Set X, IsOpen V → V ⊆ U → ∀ z ∉ V, ∀ a b : ℝ, 0 ≤ b →
      (∀ x ∈ frontier V, w x ≤ a + b * dist x z) → ∀ x ∈ V, w x ≤ a + b * dist x z := Iff.rfl

/-- Comparison with cones from below on `U : Set X`. -/
def SatisfiesConeComparisonBelow (U : Set X) (w : X → ℝ) : Prop :=
  ∀ V : Set X, IsOpen V → V ⊆ U → ∀ z ∉ V, ∀ a b : ℝ, 0 ≤ b →
    (∀ x ∈ frontier V, a - b * dist x z ≤ w x) → ∀ x ∈ V, a - b * dist x z ≤ w x

lemma satisfiesConeComparisonBelow_def (U : Set X) (w : X → ℝ) : SatisfiesConeComparisonBelow U w =
    (∀ V : Set X, IsOpen V → V ⊆ U → ∀ z ∉ V, ∀ a b : ℝ, 0 ≤ b →
      (∀ x ∈ frontier V, a - b * dist x z ≤ w x) → ∀ x ∈ V, a - b * dist x z ≤ w x) := rfl

@[simp, grind =]
lemma satisfiesConeComparisonBelow_iff {U : Set X} {w : X → ℝ} : SatisfiesConeComparisonBelow U w ↔
    ∀ V : Set X, IsOpen V → V ⊆ U → ∀ z ∉ V, ∀ a b : ℝ, 0 ≤ b →
      (∀ x ∈ frontier V, a - b * dist x z ≤ w x) → ∀ x ∈ V, a - b * dist x z ≤ w x := Iff.rfl

private lemma cone_dist_le (z : X) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (x y : X) :
    dist (a - b * dist x z) (a - b * dist y z) ≤ b * dist x y := by
  rw [Real.dist_eq, show (a - b * dist x z) - (a - b * dist y z) = b * (dist y z - dist x z)
      by ring, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact abs_dist_sub_le x y z) hb

private lemma dist_le_of_sub_le {f : X → ℝ} {L : ℝ} (h : ∀ x y : X, f x - f y ≤ L * dist x y)
    (x y : X) : dist (f x) (f y) ≤ L * dist x y := by
  rw [Real.dist_eq, abs_le]; exact ⟨by rw [dist_comm]; linarith [h y x], h x y⟩

end Definitions

/-- On any metric space `X`, an optimal real-valued extension satisfying comparison with cones from
both above and below on `Aᶜ` is an AMLE of `u` from `A`. -/
theorem isAMLEOn_of_coneComparison [MetricSpace X] {u u' : X → ℝ} {A : Set X}
    (hopt : IsOptimalExtensionOn u A u') (hcca : SatisfiesConeComparisonAbove Aᶜ u')
    (hccb : SatisfiesConeComparisonBelow Aᶜ u') : IsAMLEOn u A u' := by
  refine ⟨hopt, fun V hV_open _ hV_sub ↦ ?_⟩
  have hu' : IsLipschitz u' := hopt.2.1
  let K : ℝ := lipschitzSeminorm ((frontier V).domRestrict u')
  have hK : 0 ≤ K := lipschitzSeminorm_nonneg _
  refine le_antisymm ((lipschitzSeminorm_restrict_le_iff (hu'.restrict V) hK).mpr ?_)
    (lipschitzSeminorm_restrict_closure_eq hu'.continuous.continuousOn (hu'.restrict V) ▸
      lipschitzSeminorm_restrict_mono frontier_subset_closure (hu'.restrict _))
  have hhalf : ∀ x ∈ V, ∀ y ∈ V, u' x - u' y ≤ K * dist x y := fun x hx y hy ↦ by
    have hfront_le : ∀ p ∈ frontier V, u' p ≤ u' y + K * dist p y := fun p hp ↦ by
      have hp_not : p ∉ V := by rw [frontier, hV_open.interior_eq] at hp; exact hp.2
      have hbelow := hccb V hV_open hV_sub p hp_not (u' p) K hK (fun q hq ↦ by
        have hdist := (lipschitzSeminorm_restrict_le_iff (hu'.restrict _) hK).mp le_rfl p hp q hq
        rw [Real.dist_eq, dist_comm] at hdist; linarith [(abs_le.mp hdist).2]) y hy
      rw [dist_comm] at hbelow; linarith
    by_cases hxy : x = y
    · subst hxy; simp
    · let V' : Set X := V \ {y}
      have hV'_open : IsOpen V' := hV_open.sdiff isClosed_singleton
      have hfront' : ∀ p ∈ frontier V', u' p ≤ u' y + K * dist p y := fun p hp ↦ by
        rw [frontier, hV'_open.interior_eq] at hp
        by_cases hpy : p = y
        · subst hpy; simp
        · exact hfront_le p (by rw [frontier, hV_open.interior_eq]
                                exact ⟨closure_mono sdiff_subset hp.1, fun h ↦ hp.2 ⟨h, hpy⟩⟩)
      linarith [hcca V' hV'_open (sdiff_subset.trans hV_sub) y (fun h ↦ h.2 rfl)
        (u' y) K hK hfront' x ⟨hx, hxy⟩]
  intro x hx y hy; rw [Real.dist_eq, abs_le]
  exact ⟨by rw [dist_comm]; linarith [hhalf y hy x hx], hhalf x hx y hy⟩

section PerronExistence

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma coneComparisonAbove_of_lipschitz_of_le {v : X → ℝ} {L : ℝ}
    (hv : ∀ x y : X, dist (v x) (v y) ≤ L * dist x y) {V : Set X} (hV : IsOpen V) {z : X}
    (hz : z ∉ V) {a b : ℝ} (hLb : L ≤ b) (hfront : ∀ p ∈ frontier V, v p ≤ a + b * dist p z)
    {x : X} (hx : x ∈ V) : v x ≤ a + b * dist x z := by
  obtain ⟨p, hpt, hsum⟩ := exists_frontier_between hV hx hz
  have hv_xp : v x - v p ≤ L * dist x p := (abs_le.mp (by simpa [Real.dist_eq] using hv x p)).2
  have hL_le : L * dist x p ≤ b * dist x p := mul_le_mul_of_nonneg_right hLb dist_nonneg
  linarith [hfront p hpt, show b * dist x p + b * dist p z = b * dist x z by rw [← mul_add, hsum]]

private lemma coneComparisonBelow_of_lipschitz_of_le {v : X → ℝ} {L : ℝ}
    (hv : ∀ x y : X, dist (v x) (v y) ≤ L * dist x y) {V : Set X} (hV : IsOpen V) {z : X}
    (hz : z ∉ V) {a b : ℝ} (hLb : L ≤ b) (hfront : ∀ p ∈ frontier V, a - b * dist p z ≤ v p)
    {x : X} (hx : x ∈ V) : a - b * dist x z ≤ v x := by
  linarith [coneComparisonAbove_of_lipschitz_of_le (v := fun q ↦ -v q)
    (fun p q ↦ by simpa [dist_neg_neg] using hv p q) hV hz hLb (a := -a)
    (fun p hp ↦ by linarith [hfront p hp]) hx]

private noncomputable def mcShaneLower (u : X → ℝ) (A : Set X) (L : ℝ) (x : X) : ℝ :=
  sSup {r : ℝ | ∃ a ∈ A, r = u a - L * dist x a}

private lemma mcShaneLower_spec {u : X → ℝ} {A : Set X} {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hA_ne : A.Nonempty) (hu : ∀ a ∈ A, ∀ b ∈ A, dist (u a) (u b) ≤ L * dist a b) :
    EqOn (mcShaneLower u A L) u A ∧
      (∀ x y : X, dist (mcShaneLower u A L x) (mcShaneLower u A L y) ≤ L * dist x y) ∧
      SatisfiesConeComparisonAbove Aᶜ (mcShaneLower u A L) := by
  have hne : ∀ x : X, {r : ℝ | ∃ a ∈ A, r = u a - L * dist x a}.Nonempty := fun x ↦
    let ⟨a₀, ha₀⟩ := hA_ne; ⟨u a₀ - L * dist x a₀, a₀, ha₀, rfl⟩
  have hbdd : ∀ x : X, BddAbove {r : ℝ | ∃ a ∈ A, r = u a - L * dist x a} := fun x ↦ by
    obtain ⟨a₀, ha₀⟩ := hA_ne; refine ⟨u a₀ + L * dist x a₀, ?_⟩; rintro _ ⟨a, ha, rfl⟩
    have h1 : u a - u a₀ ≤ L * dist a a₀ :=
      (abs_le.mp (by simpa [Real.dist_eq] using hu a ha a₀ ha₀)).2
    have h2 : dist a a₀ ≤ dist x a + dist x a₀ := by rw [dist_comm x a]; exact dist_triangle a x a₀
    nlinarith
  have heq : EqOn (mcShaneLower u A L) u A := fun x hx ↦
    le_antisymm (csSup_le (hne x) (by
      rintro _ ⟨a, ha, rfl⟩; have h := hu a ha x hx; rw [Real.dist_eq, dist_comm a x] at h
      linarith [(abs_le.mp h).2])) (le_csSup (hbdd x) ⟨x, hx, by simp⟩)
  have hlip : ∀ x y : X, dist (mcShaneLower u A L x) (mcShaneLower u A L y) ≤ L * dist x y :=
    dist_le_of_sub_le fun x y ↦ by
      suffices h : mcShaneLower u A L x ≤ mcShaneLower u A L y + L * dist x y by linarith
      refine csSup_le (hne x) ?_; rintro _ ⟨a, ha, rfl⟩
      have hle : u a - L * dist y a ≤ mcShaneLower u A L y := le_csSup (hbdd y) ⟨a, ha, rfl⟩
      have htri : dist y a ≤ dist x y + dist x a := by rw [dist_comm x y]; exact dist_triangle y x a
      nlinarith
  refine ⟨heq, hlip, fun V hV hVA z hz a b hb hfront x hx ↦ ?_⟩
  rcases le_total L b with hLb | hbL
  · exact coneComparisonAbove_of_lipschitz_of_le hlip hV hz hLb hfront hx
  · refine csSup_le (hne x) ?_; rintro _ ⟨q, hqA, rfl⟩
    obtain ⟨p, hpt, hsum⟩ := exists_frontier_between hV hx fun hqV ↦ hVA hqV hqA
    have hmp : u q - L * dist p q ≤ mcShaneLower u A L p := le_csSup (hbdd p) ⟨q, hqA, rfl⟩
    have htri : dist p z ≤ dist x z + dist x p := by
      rw [dist_comm x p]; exact (dist_triangle p x z).trans_eq (add_comm _ _)
    nlinarith [hfront p hpt, dist_nonneg (x := x) (y := p)]

private lemma coneComparisonAbove_bump {A V : Set X} {w : X → ℝ} (hV : IsOpen V)
    (hw_cont : Continuous w) (hw_cca : SatisfiesConeComparisonAbove Aᶜ w) {z : X} (hz : z ∉ V)
    {a b : ℝ} (hb : 0 ≤ b) (hfront : ∀ p ∈ frontier V, a - b * dist p z ≤ w p) :
    let φ : X → ℝ := fun x ↦ a - b * dist x z; let W : Set X := V ∩ {x : X | w x < φ x}
    let w' : X → ℝ := piecewiseOfDisjointOpen (fun _ : Unit ↦ W) (fun _ ↦ φ) w
    IsOpen W ∧ EqOn φ w (frontier W) ∧ SatisfiesConeComparisonAbove Aᶜ w' := by
  intro φ W w'
  have hφ_cont : Continuous φ :=
    (isLipschitz_iff_exists_real.mpr ⟨b, hb, cone_dist_le z a hb⟩).continuous
  have hW_open : IsOpen W := hV.inter (isOpen_lt hw_cont hφ_cont)
  have hφ_eq_w : EqOn φ w (frontier W) := fun p hp ↦ by
    rw [frontier, hW_open.interior_eq] at hp
    obtain ⟨seq, hseqW, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hp.1
    refine le_antisymm ?_ (le_of_tendsto_of_tendsto' ((hw_cont.tendsto p).comp hseq_tend)
      ((hφ_cont.tendsto p).comp hseq_tend) fun n ↦ (hseqW n).2.le)
    by_cases hpV : p ∈ V; · by_contra hgt; exact hp.2 ⟨hpV, not_le.mp hgt⟩
    · exact hfront p (by rw [frontier, hV.interior_eq]
                         exact ⟨closure_mono inter_subset_left hp.1, hpV⟩)
  have hw'_mem : ∀ {x}, x ∈ W → w' x = φ x := fun hx ↦
    piecewiseOfDisjointOpen_apply_of_mem (i := ()) (fun _ _ h ↦ (h rfl).elim) (fun _ ↦ φ) w hx
  have hw'_not : ∀ {x}, x ∉ W → w' x = w x := fun hx ↦
    piecewiseOfDisjointOpen_apply_of_not_mem (fun _ ↦ φ) w fun _ ↦ hx
  have hw_le_w' : ∀ x : X, w x ≤ w' x := fun x ↦ by
    by_cases hx : x ∈ W; · rw [hw'_mem hx]; exact hx.2.le
    · rw [hw'_not hx]
  refine ⟨hW_open, hφ_eq_w, fun O hO hOA ζ hζ α β hβ hOfront x hxO ↦ ?_⟩
  have hw_on_O : ∀ y ∈ O, w y ≤ α + β * dist y ζ :=
    hw_cca O hO hOA ζ hζ α β hβ fun p hp ↦ (hw_le_w' p).trans (hOfront p hp)
  by_cases hxW : x ∈ W
  · rw [hw'_mem hxW]; let O' : Set X := O ∩ W; have hO'_open : IsOpen O' := hO.inter hW_open
    have hO'front : ∀ p ∈ frontier O', φ p ≤ α + β * dist p ζ := fun p hp ↦ by
      rw [frontier, hO'_open.interior_eq] at hp
      have hp_clO : p ∈ closure O := closure_mono inter_subset_left hp.1
      have hp_clW : p ∈ closure W := closure_mono inter_subset_right hp.1
      by_cases hpW : p ∈ W
      · rw [← hw'_mem hpW]; exact hOfront p (by
          rw [frontier, hO.interior_eq]; exact ⟨hp_clO, fun hpO ↦ hp.2 ⟨hpO, hpW⟩⟩)
      · rw [hφ_eq_w (by rw [frontier, hW_open.interior_eq]; exact ⟨hp_clW, hpW⟩)]
        by_cases hpO : p ∈ O; · exact hw_on_O p hpO
        · rw [← hw'_not hpW]
          exact hOfront p (by rw [frontier, hO.interior_eq]; exact ⟨hp_clO, hpO⟩)
    rcases le_total b β with hbβ | hβb
    · exact coneComparisonAbove_of_lipschitz_of_le (cone_dist_le z a hb) hO'_open
        (fun h ↦ hζ h.1) hbβ hO'front ⟨hxO, hxW⟩
    · obtain ⟨p, hpt, hsum⟩ := exists_frontier_between hO'_open ⟨hxO, hxW⟩ (fun h ↦ hz h.2.1)
      have hp_bd : φ p ≤ α + β * dist p ζ := hO'front p hpt
      have htri : dist p ζ ≤ dist x ζ + dist x p := by
        rw [dist_comm x p]; exact (dist_triangle p x ζ).trans_eq (add_comm _ _)
      dsimp only [φ] at hp_bd ⊢; nlinarith [dist_nonneg (x := x) (y := p)]
  · rw [hw'_not hxW]; exact hw_on_O x hxO

/-- **Existence of scalar AMLEs on arbitrary real normed spaces (Milman's theorem)**: for any real
normed space `X`, any subset `A ⊆ X`, and any real-valued function `u : X → ℝ` with
`IsLipschitz (A.domRestrict u)`, there exists `u' : X → ℝ` with `IsAMLEOn u A u'`. -/
theorem exists_isAMLEOn_real {A : Set X} {u : X → ℝ} (hu : IsLipschitz (A.domRestrict u)) :
    ∃ u' : X → ℝ, IsAMLEOn u A u' := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · refine ⟨fun _ ↦ 0, ⟨eqOn_empty _ _, isLipschitz_const 0, ?_⟩, fun V _ _ _ ↦
      (lipschitzSeminorm_const (X := V) (0 : ℝ)).trans
        (lipschitzSeminorm_const (X := frontier V) (0 : ℝ)).symm⟩
    rw [lipschitzSeminorm_const, lipschitzSeminorm_restrict_subsingleton subsingleton_empty]
  let L : ℝ := lipschitzSeminorm (A.domRestrict u)
  have hL_nonneg : 0 ≤ L := lipschitzSeminorm_nonneg _
  let F : Set (X → ℝ) := {v | EqOn v u A ∧ (∀ x y : X, dist (v x) (v y) ≤ L * dist x y) ∧
    SatisfiesConeComparisonAbove Aᶜ v}
  have hm_mem : mcShaneLower u A L ∈ F :=
    mcShaneLower_spec hL_nonneg hA_ne ((lipschitzSeminorm_restrict_le_iff hu hL_nonneg).mp le_rfl)
  have hF_ne : ∀ x : X, {r : ℝ | ∃ v ∈ F, r = v x}.Nonempty := fun x ↦
    ⟨mcShaneLower u A L x, mcShaneLower u A L, hm_mem, rfl⟩
  have hF_bdd : ∀ x : X, BddAbove {r : ℝ | ∃ v ∈ F, r = v x} := fun x ↦ by
    obtain ⟨a₀, ha₀⟩ := hA_ne; refine ⟨u a₀ + L * dist x a₀, ?_⟩; rintro _ ⟨v, hvF, rfl⟩
    have h := hvF.2.1 x a₀; rw [Real.dist_eq, hvF.1 ha₀] at h; linarith [(abs_le.mp h).2]
  let w : X → ℝ := fun x ↦ sSup {r : ℝ | ∃ v ∈ F, r = v x}
  have hv_le_w : ∀ {v : X → ℝ}, v ∈ F → ∀ x : X, v x ≤ w x := fun hvF x ↦
    le_csSup (hF_bdd x) ⟨_, hvF, rfl⟩
  have hw_eq : EqOn w u A := fun x hx ↦
    le_antisymm (csSup_le (hF_ne x) (by rintro _ ⟨v, hvF, rfl⟩; exact (hvF.1 hx).le))
      ((hm_mem.1 hx).symm.le.trans (hv_le_w hm_mem x))
  have hw_lip : ∀ x y : X, dist (w x) (w y) ≤ L * dist x y := dist_le_of_sub_le fun x y ↦ by
    suffices h : w x ≤ w y + L * dist x y by linarith
    refine csSup_le (hF_ne x) ?_; rintro _ ⟨v, hvF, rfl⟩
    have h1 := hvF.2.1 x y; rw [Real.dist_eq] at h1; linarith [(abs_le.mp h1).2, hv_le_w hvF y]
  have hw_isLip : IsLipschitz w := isLipschitz_iff_exists_real.mpr ⟨L, hL_nonneg, hw_lip⟩
  have hw_cca : SatisfiesConeComparisonAbove Aᶜ w := fun V hV hVA z hz a b hb hfront x hx ↦
    csSup_le (hF_ne x) (by
      rintro _ ⟨v, hvF, rfl⟩
      exact hvF.2.2 V hV hVA z hz a b hb (fun p hp ↦ (hv_le_w hvF p).trans (hfront p hp)) x hx)
  have hw_ccb : SatisfiesConeComparisonBelow Aᶜ w := fun V hV hVA z hz a b hb hfront x₀ hx₀ ↦ by
    rcases le_total L b with hLb | hbL
    · exact coneComparisonBelow_of_lipschitz_of_le hw_lip hV hz hLb hfront hx₀
    · by_contra hlt; push Not at hlt
      obtain ⟨hW_open, hφ_eq_w, hw'_cca⟩ :=
        coneComparisonAbove_bump hV hw_isLip.continuous hw_cca hz hb hfront
      let φ : X → ℝ := fun x ↦ a - b * dist x z; let W : Set X := V ∩ {x : X | w x < φ x}
      let w' : X → ℝ := piecewiseOfDisjointOpen (fun _ : Unit ↦ W) (fun _ ↦ φ) w
      have hw'_lip : LipschitzWith ⟨L, hL_nonneg⟩ w' :=
        lipschitzWith_piecewise_of_disjoint_open (LipschitzWith.of_dist_le_mul hw_lip)
          (fun _ ↦ hW_open) (fun _ _ h ↦ (h rfl).elim)
          (fun _ ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦
            (cone_dist_le z a hb x y).trans (mul_le_mul_of_nonneg_right hbL dist_nonneg))
          (fun _ ↦ hφ_eq_w)
      have hw'_eq : EqOn w' u A := fun x hxA ↦ by
        dsimp only [w']
        rw [piecewiseOfDisjointOpen_apply_of_not_mem (U := fun _ : Unit ↦ W) (fun _ ↦ φ) w
          (fun _ hxW ↦ hVA hxW.1 hxA), hw_eq hxA]
      have hle_x₀ : w' x₀ ≤ w x₀ := hv_le_w ⟨hw'_eq, hw'_lip.dist_le_mul, hw'_cca⟩ x₀
      dsimp only [w'] at hle_x₀
      rw [piecewiseOfDisjointOpen_apply_of_mem (U := fun _ : Unit ↦ W) (i := ())
        (fun _ _ h ↦ (h rfl).elim) (fun _ ↦ φ) w ⟨hx₀, hlt⟩] at hle_x₀
      exact not_lt_of_ge hle_x₀ hlt
  exact ⟨w, isAMLEOn_of_coneComparison ⟨hw_eq, hw_isLip, le_antisymm
    (lipschitzSeminorm_le_of_forall hL_nonneg hw_lip)
    (lipschitzSeminorm_restrict_congr hw_eq ▸ lipschitzSeminorm_restrict_le hw_isLip A)⟩
    hw_cca hw_ccb⟩

end PerronExistence
end ConeComparison

section Witnesses

private lemma exists_frontier_interval_in_Icc_zero_one {V : Set ℝ} (hV_open : IsOpen V)
    {p : ℝ} (hpV : p ∈ V) (hp0 : 0 < p) (hp1 : p < 1) (h0V : (0 : ℝ) ∉ V) (h1V : (1 : ℝ) ∉ V) :
    ∃ a ∈ frontier V, ∃ b ∈ frontier V, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      a < p ∧ p < b ∧ ∀ x ∈ Ioo a b, x ∈ V := by
  obtain ⟨t₁, ht₁, ha_f, hin₁⟩ := exists_segment_exit_frontier hV_open hpV h0V
  obtain ⟨t₂, ht₂, hb_f, hin₂⟩ := exists_segment_exit_frontier hV_open hpV h1V
  let a : ℝ := (1 - t₁) * p; let b : ℝ := (1 - t₂) * p + t₂
  refine ⟨a, by simpa [a, smul_eq_mul] using ha_f, b, by simpa [b, smul_eq_mul] using hb_f,
    ⟨by dsimp only [a]; nlinarith [ht₁.2], by dsimp only [a]; nlinarith [ht₁.1]⟩,
    ⟨by dsimp only [b]; nlinarith [ht₂.1], by dsimp only [b]; nlinarith [ht₂.2]⟩,
    by dsimp only [a]; nlinarith [ht₁.1], by dsimp only [b]; nlinarith [ht₂.1], fun x hx ↦ ?_⟩
  rcases le_total x p with hxp | hpx
  · have heq : (1 - (p - x) / p) • p + ((p - x) / p) • (0 : ℝ) = x := by
      simp only [smul_eq_mul, mul_zero, add_zero]; field_simp [hp0.ne']; ring
    exact heq ▸ hin₁ _ ⟨div_nonneg (sub_nonneg.mpr hxp) hp0.le,
      (div_lt_iff₀ hp0).mpr (by dsimp only [a] at hx; nlinarith [hx.1])⟩
  · have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have heq : (1 - (x - p) / (1 - p)) • p + ((x - p) / (1 - p)) • (1 : ℝ) = x := by
      simp only [smul_eq_mul, mul_one]; field_simp [h1p.ne']; ring
    exact heq ▸ hin₂ _ ⟨div_nonneg (sub_nonneg.mpr hpx) h1p.le,
      (div_lt_iff₀ h1p).mpr (by dsimp only [b] at hx; nlinarith [hx.2])⟩

private lemma affine_bound_on_Ioo {V : Set ℝ} (hV : IsOpen V) (hV_sub : V ⊆ Ioo (0 : ℝ) 1)
    {z c d s : ℝ} (hz : z ∉ V) (hfront : ∀ p ∈ frontier V, s * p ≤ c + d * dist p z)
    {x : ℝ} (hx : x ∈ V) : s * x ≤ c + d * dist x z := by
  obtain ⟨a, ha_f, b, hb_f, -, -, hax, hxb, hin⟩ := exists_frontier_interval_in_Icc_zero_one hV hx
    (hV_sub hx).1 (hV_sub hx).2 (fun h ↦ lt_irrefl 0 (hV_sub h).1)
    (fun h ↦ lt_irrefl 1 (hV_sub h).2)
  have hza : z ≤ a ∨ b ≤ z := by by_contra hnot; push Not at hnot; exact hz (hin z hnot)
  have ha_le : s * a ≤ c + d * |a - z| := by simpa [Real.dist_eq] using hfront a ha_f
  have hb_le : s * b ≤ c + d * |b - z| := by simpa [Real.dist_eq] using hfront b hb_f
  rw [Real.dist_eq]; rcases hza with hza | hzb
  · rw [abs_of_nonneg (by linarith)] at ha_le hb_le ⊢
    nlinarith [show (b - a) * (s * x - (c + d * (x - z))) =
      (b - x) * (s * a - (c + d * (a - z))) + (x - a) * (s * b - (c + d * (b - z))) by ring]
  · rw [abs_of_nonpos (by linarith)] at ha_le hb_le ⊢
    nlinarith [show (b - a) * (s * x - (c + d * -(x - z))) =
      (b - x) * (s * a - (c + d * -(a - z))) + (x - a) * (s * b - (c + d * -(b - z))) by ring]

/-- Nontrivial positive witness for `Metric.SatisfiesConeComparisonAbove` on `ℝ`. -/
theorem satisfiesConeComparisonAbove_id_Ioo :
    SatisfiesConeComparisonAbove (Ioo (0 : ℝ) 1) (id : ℝ → ℝ) := fun _ hV hs _ hz c d _ hf _ hx ↦ by
  simpa using affine_bound_on_Ioo hV hs hz (s := 1) (c := c) (d := d)
    (fun p hp ↦ by simpa using hf p hp) hx

/-- Nontrivial positive witness for `Metric.SatisfiesConeComparisonBelow` on `ℝ`. -/
theorem satisfiesConeComparisonBelow_id_Ioo :
    SatisfiesConeComparisonBelow (Ioo (0 : ℝ) 1) (id : ℝ → ℝ) := fun _ hV hs _ hz c d _ hf x hx ↦ by
  have h := affine_bound_on_Ioo hV hs hz (s := -1) (c := -c) (d := d)
    (fun p hp ↦ by have hp' : c - d * dist p _ ≤ p := hf p hp; linarith) hx
  change c - d * dist x _ ≤ x; linarith

/-- Nontrivial positive witness on `ℝ`: `id : ℝ → ℝ` is an AMLE of its restriction to `(0, 1)ᶜ`. -/
theorem isAMLEOn_id_Ioo_compl : IsAMLEOn (id : ℝ → ℝ) (Ioo (0 : ℝ) 1)ᶜ (id : ℝ → ℝ) := by
  have hsub : (Ioo (0 : ℝ) 1)ᶜᶜ = Ioo (0 : ℝ) 1 := compl_compl _
  refine isAMLEOn_of_coneComparison ⟨eqOn_refl _ _, isLipschitz_id, ?_⟩
    (hsub.symm ▸ satisfiesConeComparisonAbove_id_Ioo)
    (hsub.symm ▸ satisfiesConeComparisonBelow_id_Ioo)
  rw [lipschitzSeminorm_id_eq_one]
  exact (le_antisymm ((lipschitzSeminorm_restrict_le isLipschitz_id _).trans
      lipschitzSeminorm_id_le_one) (le_lipschitzSeminorm_of_mul_dist_le (isLipschitz_id.restrict _)
      (x := (⟨0, fun h : (0 : ℝ) ∈ Ioo 0 1 ↦ lt_irrefl 0 h.1⟩ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ)))
      (y := (⟨1, fun h : (1 : ℝ) ∈ Ioo 0 1 ↦ lt_irrefl 1 h.2⟩ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ)))
      (by simp [Subtype.dist_eq]) (by simp [Subtype.dist_eq]))).symm

/-- Nontrivial positive witness on `ℝ`: `x ↦ max 0 (min 1 x)` is an AMLE of `id` on `{0, 1}`. -/
theorem isAMLEOn_clamp_zero_one :
    IsAMLEOn (id : ℝ → ℝ) ({0, 1} : Set ℝ) (fun x : ℝ ↦ max 0 (min 1 x)) := by
  obtain ⟨u, hu⟩ := exists_isAMLEOn_real (A := ({0, 1} : Set ℝ)) (u := id)
    (isLipschitz_id.restrict _)
  have hu0 : u 0 = 0 := hu.1.1 (by simp); have hu1 : u 1 = 1 := hu.1.1 (by simp)
  have hsemi_A : lipschitzSeminorm (({0, 1} : Set ℝ).domRestrict (id : ℝ → ℝ)) = 1 :=
    le_antisymm ((lipschitzSeminorm_restrict_le isLipschitz_id _).trans lipschitzSeminorm_id_le_one)
      (le_lipschitzSeminorm_of_mul_dist_le (isLipschitz_id.restrict _) (x := ⟨0, by simp⟩)
        (y := ⟨1, by simp⟩) (by simp [Subtype.dist_eq]) (by simp [Subtype.dist_eq]))
  have hu_lip : ∀ x y : ℝ, |u x - u y| ≤ |x - y| := fun x y ↦ by
    have h := dist_le_lipschitzSeminorm_mul_dist hu.1.2.1 x y
    rw [hu.1.2.2, hsemi_A, one_mul, Real.dist_eq, Real.dist_eq] at h; exact h
  have hconst : ∀ {V : Set ℝ} {c x : ℝ}, IsOpen V → frontier V = {c} → V ⊆ ({0, 1} : Set ℝ)ᶜ →
      x ∈ V → c ∈ closure V → u x = u c := fun hVo hf hVc hxV hc ↦ by
    have hEq0 := hu.2 _ hVo ⟨_, hxV⟩ hVc
    rw [hf, lipschitzSeminorm_restrict_subsingleton subsingleton_singleton] at hEq0
    have hd := dist_le_lipschitzSeminorm_mul_dist
      (isLipschitz_restrict_closure hu.1.2.1.continuous.continuousOn (hu.1.2.1.restrict _))
      ⟨_, subset_closure hxV⟩ ⟨_, hc⟩
    rw [lipschitzSeminorm_restrict_closure_eq hu.1.2.1.continuous.continuousOn
      (hu.1.2.1.restrict _), hEq0, zero_mul] at hd; exact dist_le_zero.mp hd
  have hEq : u = fun x : ℝ ↦ max 0 (min 1 x) := funext fun x ↦ by
    by_cases hx0 : x < 0
    · rw [hconst isOpen_Iio frontier_Iio (fun y hy hm ↦ by
          rcases hm with rfl | rfl <;> linarith [mem_Iio.mp hy]) hx0
          (closure_Iio (a := (0 : ℝ)) ▸ le_rfl), hu0,
        min_eq_right (hx0.le.trans zero_le_one), max_eq_left hx0.le]
    by_cases hx1 : 1 < x
    · rw [hconst isOpen_Ioi frontier_Ioi (fun y hy hm ↦ by
          rcases hm with rfl | rfl <;> linarith [mem_Ioi.mp hy]) hx1
          (closure_Ioi (a := (1 : ℝ)) ▸ le_rfl), hu1, min_eq_left hx1.le, max_eq_right zero_le_one]
    push Not at hx0 hx1; have h1 := hu_lip x 0; have h2 := hu_lip 1 x
    rw [hu0, sub_zero, sub_zero, abs_of_nonneg hx0] at h1
    rw [hu1, abs_of_nonneg (sub_nonneg.mpr hx1)] at h2
    rw [min_eq_right hx1, max_eq_right hx0]; linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
  exact hEq ▸ hu

/-- Sharpness witness on `ℝ`: `id` fails `IsAMLEOn` on `{0, 1}` via the unbounded ray `(1, ∞)`. -/
theorem not_isAMLEOn_id_zero_one : ¬ IsAMLEOn (id : ℝ → ℝ) ({0, 1} : Set ℝ) id := fun h ↦ by
  have hEq := h.2 (Ioi (1 : ℝ)) isOpen_Ioi ⟨2, by norm_num⟩ fun x hx hmem ↦ by
    rcases hmem with rfl | rfl <;> linarith [mem_Ioi.mp hx]
  rw [frontier_Ioi, lipschitzSeminorm_restrict_subsingleton subsingleton_singleton] at hEq
  have hge : 1 ≤ lipschitzSeminorm ((Ioi (1 : ℝ)).domRestrict (id : ℝ → ℝ)) :=
    le_lipschitzSeminorm_of_mul_dist_le (isLipschitz_id.restrict _) (x := ⟨2, by norm_num⟩)
      (y := ⟨3, by norm_num⟩) (by simp [Subtype.dist_eq]) (by simp [Subtype.dist_eq])
  linarith

/-- Nontrivial negative witness on `ℝ`: `fun x : ℝ ↦ |x|` is NOT an AMLE on `{-1, 1}`. -/
theorem not_isAMLEOn_abs_neg_one_one :
    ¬ IsAMLEOn (fun x : ℝ ↦ |x|) ({-1, 1} : Set ℝ) (fun x : ℝ ↦ |x|) := fun h ↦ by
  have hEq := h.2 (Ioo (-1 : ℝ) 1) isOpen_Ioo ⟨0, by norm_num⟩ fun x hx hmem ↦ by
    rcases hmem with rfl | rfl <;> linarith [hx.1, hx.2]
  have hzero : lipschitzSeminorm ((frontier (Ioo (-1 : ℝ) 1)).domRestrict (fun x : ℝ ↦ |x|)) = 0 :=
    le_antisymm (lipschitzSeminorm_le_of_forall le_rfl fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      rw [frontier_Ioo (by norm_num)] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp) (lipschitzSeminorm_nonneg _)
  have hge : 1 ≤ lipschitzSeminorm ((Ioo (-1 : ℝ) 1).domRestrict (fun x : ℝ ↦ |x|)) :=
    le_lipschitzSeminorm_of_mul_dist_le (isLipschitz_id.abs.restrict _) (x := ⟨0, by norm_num⟩)
      (y := ⟨1 / 2, by norm_num⟩) (by simp [Subtype.dist_eq]) (by simp [Subtype.dist_eq])
  linarith

/-- Nontrivial negative witness for `Metric.SatisfiesConeComparisonBelow` on `ℝ`. -/
theorem not_satisfiesConeComparisonBelow_abs :
    ¬ SatisfiesConeComparisonBelow (Ioo (-1 : ℝ) 1) (fun x : ℝ ↦ |x|) := fun h ↦ by
  have h0 := h (Ioo (-1 : ℝ) 1) isOpen_Ioo Subset.rfl 1 (by simp) 1 0 le_rfl (fun x hx ↦ by
    rw [frontier_Ioo (by norm_num)] at hx; rcases hx with rfl | rfl <;> norm_num) 0 (by norm_num)
  norm_num at h0

/-- Nontrivial negative witness for `Metric.SatisfiesConeComparisonAbove` on `ℝ`. -/
theorem not_satisfiesConeComparisonAbove_neg_abs :
    ¬ SatisfiesConeComparisonAbove (Ioo (-1 : ℝ) 1) (fun x : ℝ ↦ -|x|) := fun h ↦ by
  have h0 := h (Ioo (-1 : ℝ) 1) isOpen_Ioo Subset.rfl 1 (by simp) (-1) 0 le_rfl (fun x hx ↦ by
    rw [frontier_Ioo (by norm_num)] at hx; rcases hx with rfl | rfl <;> norm_num) 0 (by norm_num)
  norm_num at h0

end Witnesses
end Metric
