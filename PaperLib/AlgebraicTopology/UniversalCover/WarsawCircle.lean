module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.Homotopy.Lifting

/-!
# The Warsaw Circle and Failure of Covering-Space Lifting

This module constructs the planar Warsaw circle $W \subseteq \mathbb{R}^2$, establishes that $W$ is
compact and that collapsing the closed topologist's sine curve $S \subseteq W$ yields a space
homeomorphic to $S^1$ (`TauCeti.warsawQuotientHomeomorphCircle`), and proves that the quotient map
$W \to W / S \simeq S^1$ admits no continuous lift along the exponential covering map
$\mathbb{R} \to S^1$, $t \mapsto e^{2\pi i t}$ (compare Hatcher, *Algebraic Topology*, §1.3,
Exercise 1.3.7, and Munkres, *Topology*, §79).

Because $W$ fails to be locally path-connected along the vertical limit segment
$\{0\} \times [-1, 1]$, this provides a concrete non-lifting counterexample contrasting with the
positive lifting witness `TauCeti.unitInterval_lift_circle_exp` over the locally path-connected
simply connected unit interval $I$.

## Main declarations

- `TauCeti.warsawSineCurve`, `TauCeti.warsawLimitSegment`, `TauCeti.warsawArc`,
  `TauCeti.warsawCircleSet`, `TauCeti.WarsawCircle`, `TauCeti.instNontrivialWarsawCircle`: the open
  topologist's sine curve, its vertical limit segment, the closing polygonal arc, and the
  nontrivial Warsaw circle subspace of $\mathbb{R}^2$.
- `TauCeti.warsawClosedPart`, `TauCeti.warsawCollapseSetoid`: the closed topologist's sine curve
  inside `WarsawCircle` and the equivalence relation collapsing it to a single point.
- `TauCeti.isConnected_warsawClosedPart`: connectedness of the closed topologist's sine curve.
- `TauCeti.isCompact_warsawCircleSet`, `TauCeti.instCompactSpaceWarsawCircle`: compactness of the
  Warsaw circle.
- `TauCeti.warsawQuotientHomeomorphCircle`: explicit homeomorphism
  `Quotient warsawCollapseSetoid ≃ₜ Circle`.
- `TauCeti.warsawCircle_quotient_no_lift`, `TauCeti.warsawCircle_exists_no_lift`: non-existence of
  a continuous lift of the quotient map $W \to W / S \simeq S^1$ to $\mathbb{R}$ (for any
  homeomorphism $W / S \simeq_t S^1$, and unconditionally via `warsawQuotientHomeomorphCircle`).
- `TauCeti.unitInterval_lift_circle_exp`: positive contrast witness showing that every continuous
  map $I \to S^1$ on the unit interval lifts continuously to $\mathbb{R}$.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

/-- The open topologist's sine curve
$\{(x, \sin(\pi / x)) \mid 0 < x \le 1\} \subseteq \mathbb{R}^2$. -/
@[expose] def warsawSineCurve : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (Real.pi / p.1)}

/-- Defining formula for `TauCeti.warsawSineCurve`. -/
theorem warsawSineCurve_def :
    warsawSineCurve = {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (Real.pi / p.1)} :=
  rfl

/-- Membership characterization for `TauCeti.warsawSineCurve`. -/
@[grind =]
theorem mem_warsawSineCurve_iff {p : ℝ × ℝ} :
    p ∈ warsawSineCurve ↔ p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (Real.pi / p.1) :=
  Iff.rfl

/-- The vertical limit segment $\{0\} \times [-1, 1] \subseteq \mathbb{R}^2$ of the topologist's
sine curve. -/
@[expose] def warsawLimitSegment : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1}

/-- Defining formula for `TauCeti.warsawLimitSegment`. -/
theorem warsawLimitSegment_def :
    warsawLimitSegment = {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1} :=
  rfl

/-- Membership characterization for `TauCeti.warsawLimitSegment`. -/
@[grind =]
theorem mem_warsawLimitSegment_iff {p : ℝ × ℝ} :
    p ∈ warsawLimitSegment ↔ p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- The polygonal closing arc joining $(0, -1)$ to $(1, 0)$ through $(0, -2)$ and $(1, -2)$. -/
@[expose] def warsawArc : Set (ℝ × ℝ) :=
  {p | (p.1 = 0 ∧ p.2 ∈ Icc (-2 : ℝ) (-1)) ∨
    (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = -2) ∨
    (p.1 = 1 ∧ p.2 ∈ Icc (-2 : ℝ) 0)}

/-- Defining formula for `TauCeti.warsawArc`. -/
theorem warsawArc_def :
    warsawArc = {p : ℝ × ℝ | (p.1 = 0 ∧ p.2 ∈ Icc (-2 : ℝ) (-1)) ∨
      (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = -2) ∨ (p.1 = 1 ∧ p.2 ∈ Icc (-2 : ℝ) 0)} :=
  rfl

/-- Membership characterization for `TauCeti.warsawArc`. -/
@[grind =]
theorem mem_warsawArc_iff {p : ℝ × ℝ} :
    p ∈ warsawArc ↔ (p.1 = 0 ∧ p.2 ∈ Icc (-2 : ℝ) (-1)) ∨
      (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = -2) ∨ (p.1 = 1 ∧ p.2 ∈ Icc (-2 : ℝ) 0) :=
  Iff.rfl

/-- The Warsaw circle subset $W \subseteq \mathbb{R}^2$, union of the topologist's sine curve,
its vertical limit segment, and the closing polygonal arc. -/
@[expose] def warsawCircleSet : Set (ℝ × ℝ) :=
  warsawSineCurve ∪ warsawLimitSegment ∪ warsawArc

/-- Defining formula for `TauCeti.warsawCircleSet`. -/
theorem warsawCircleSet_def :
    warsawCircleSet = warsawSineCurve ∪ warsawLimitSegment ∪ warsawArc :=
  rfl

/-- Membership characterization for `TauCeti.warsawCircleSet`. -/
@[grind =]
theorem mem_warsawCircleSet_iff {p : ℝ × ℝ} :
    p ∈ warsawCircleSet ↔ p ∈ warsawSineCurve ∨ p ∈ warsawLimitSegment ∨ p ∈ warsawArc := by
  simp [warsawCircleSet, or_assoc]

/-- The Warsaw circle as a topological subspace of $\mathbb{R}^2$. -/
abbrev WarsawCircle : Type :=
  warsawCircleSet

/-- `WarsawCircle` is nontrivial, witnessed by `(0, 0) ≠ (1, 0)`. -/
scoped instance instNontrivialWarsawCircle : Nontrivial WarsawCircle := by
  refine ⟨⟨(0, 0), Or.inl (Or.inr ⟨rfl, by norm_num, by norm_num⟩)⟩,
    ⟨(1, 0), Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩, fun h ↦ ?_⟩
  have h1 : (0 : ℝ) = 1 := congrArg (fun y : WarsawCircle ↦ y.val.1) h
  norm_num at h1

/-- The closed topologist's sine curve inside `WarsawCircle`. -/
@[expose] def warsawClosedPart : Set WarsawCircle :=
  {y | y.val ∈ warsawSineCurve ∪ warsawLimitSegment}

/-- Defining formula for `TauCeti.warsawClosedPart`. -/
theorem warsawClosedPart_def :
    warsawClosedPart = {y : WarsawCircle | y.val ∈ warsawSineCurve ∪ warsawLimitSegment} :=
  rfl

/-- Membership characterization for `TauCeti.warsawClosedPart`. -/
@[grind =]
theorem mem_warsawClosedPart_iff {y : WarsawCircle} :
    y ∈ warsawClosedPart ↔ y.val ∈ warsawSineCurve ∨ y.val ∈ warsawLimitSegment :=
  Iff.rfl

/-- The equivalence relation on `WarsawCircle` collapsing the closed topologist's sine curve
`warsawClosedPart` to a single point. -/
@[expose] def warsawCollapseSetoid : Setoid WarsawCircle where
  r a b := a = b ∨ (a ∈ warsawClosedPart ∧ b ∈ warsawClosedPart)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩),
     fun hab hbc ↦ by
      rcases hab with rfl | ⟨ha, _⟩
      · exact hbc
      · rcases hbc with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, ‹_›⟩
        · exact Or.inr ⟨ha, hc⟩⟩

/-- Equivalence characterization for `TauCeti.warsawCollapseSetoid`. -/
@[grind =]
theorem warsawCollapseSetoid_rel_iff {a b : WarsawCircle} :
    warsawCollapseSetoid.r a b ↔ a = b ∨ (a ∈ warsawClosedPart ∧ b ∈ warsawClosedPart) :=
  Iff.rfl

private theorem warsawLimitSegment_subset_closure_sineCurve :
    warsawLimitSegment ⊆ closure warsawSineCurve := by
  rintro ⟨x, y⟩ ⟨rfl, hy1, hy2⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  set θ : ℝ := Real.arcsin y
  have hθ_lo : -(Real.pi / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin y
  have hpi : 0 < Real.pi := Real.pi_pos
  set d : ℝ := 2 * ((N : ℝ) + 1) + θ / Real.pi
  have h1 : -(1 / 2 : ℝ) ≤ θ / Real.pi := by rw [le_div_iff₀ hpi]; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd_gt1 : 1 < d := by linarith
  have hd_gt_inv : 1 / ε < d := by linarith
  have hd_pos : 0 < d := by linarith
  refine ⟨(1 / d, Real.sin (Real.pi / (1 / d))), ?_, ?_⟩
  · refine ⟨⟨by positivity, (div_le_one hd_pos).mpr hd_gt1.le⟩, rfl⟩
  · have hsin : Real.sin (Real.pi / (1 / d)) = y := by
      have harg : Real.pi / (1 / d) = θ + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [one_div, div_inv_eq_mul]
        push_cast
        have hpi_ne : Real.pi ≠ 0 := hpi.ne'
        dsimp only [d]
        field_simp [hpi_ne]
        ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy1 hy2]
    rw [hsin, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (one_div_pos.mpr hd_pos)]
    exact (div_lt_iff₀ hd_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd_gt_inv)

/-- The closed topologist's sine curve `warsawClosedPart` is connected in `WarsawCircle`. -/
theorem isConnected_warsawClosedPart : IsConnected warsawClosedPart := by
  have hImg : (fun x : ℝ ↦ (x, Real.sin (Real.pi / x))) '' Ioc (0 : ℝ) 1 = warsawSineCurve := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_warsawSineCurve_iff, Prod.mk.injEq]
    exact ⟨fun ⟨t, ht, htx, hty⟩ ↦ ⟨htx ▸ ht, hty.symm.trans (by rw [htx])⟩,
      fun ⟨hx, hy⟩ ↦ ⟨x, hx, rfl, hy.symm⟩⟩
  have hCont : ContinuousOn (fun x : ℝ ↦ (x, Real.sin (Real.pi / x))) (Ioc (0 : ℝ) 1) := by
    refine continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt hx.1
  have hSineConn : IsConnected warsawSineCurve := by
    rw [← hImg]
    exact isConnected_Ioc zero_lt_one |>.image _ hCont
  have hClosedConn : IsConnected (warsawSineCurve ∪ warsawLimitSegment) :=
    hSineConn.subset_closure subset_union_left
      (union_subset subset_closure warsawLimitSegment_subset_closure_sineCurve)
  have hPre : Subtype.val '' warsawClosedPart = warsawSineCurve ∪ warsawLimitSegment := by
    ext p
    simp only [mem_image, mem_warsawClosedPart_iff, Subtype.exists, mem_warsawCircleSet_iff]
    refine ⟨fun ⟨q, _, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨p, ?_, hp, rfl⟩⟩
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine ⟨⟨⟨(0, 0), Or.inl (Or.inr ⟨rfl, by norm_num, by norm_num⟩)⟩,
    Or.inr ⟨rfl, by norm_num, by norm_num⟩⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, hPre]
  exact hClosedConn.isPreconnected

private theorem isClosed_warsawSineCurve_union_limit :
    IsClosed (warsawSineCurve ∪ warsawLimitSegment) := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, y⟩ hxy
  have hBox : warsawSineCurve ∪ warsawLimitSegment ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨a, b⟩ (⟨⟨ha0, ha1⟩, hb⟩ | ⟨rfl, hb⟩)
    · dsimp at ha0 ha1 hb
      exact ⟨⟨ha0.le, ha1⟩, hb ▸ Real.neg_one_le_sin _, hb ▸ Real.sin_le_one _⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, hb⟩
  have hxyBox : (x, y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    (isClosed_Icc.prod isClosed_Icc).closure_subset_iff.mpr hBox hxy
  rcases eq_or_lt_of_le hxyBox.1.1 with rfl | hx_pos
  · exact Or.inr ⟨rfl, hxyBox.2⟩
  · refine Or.inl ⟨⟨hx_pos, hxyBox.1.2⟩, ?_⟩
    have hSinCont : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 - Real.sin (Real.pi / p.1)) (x, y) := by
      refine continuousAt_snd.sub (Real.continuous_sin.continuousAt.comp ?_)
      exact continuousAt_const.div continuousAt_fst hx_pos.ne'
    have hMemSine : (x, y) ∈ closure warsawSineCurve := by
      rw [mem_closure_iff] at hxy ⊢
      intro U hU hxyU
      have hU' : IsOpen (U ∩ (Ioi (0 : ℝ) ×ˢ univ)) := hU.inter (isOpen_Ioi.prod isOpen_univ)
      obtain ⟨q, ⟨hqU, hq0, _⟩, hqS | hqL⟩ := hxy _ hU' ⟨hxyU, hx_pos, trivial⟩
      · exact ⟨q, hqU, hqS⟩
      · exact absurd hqL.1 hq0.ne'
    have hZero : (x, y).2 - Real.sin (Real.pi / (x, y).1) = 0 := by
      by_contra hne
      have hNear : (fun p : ℝ × ℝ ↦ p.2 - Real.sin (Real.pi / p.1)) ⁻¹' {0}ᶜ ∈ 𝓝 (x, y) :=
        hSinCont.preimage_mem_nhds (isOpen_ne.mem_nhds hne)
      obtain ⟨q, hq1, hq2⟩ := (mem_closure_iff_nhds.mp hMemSine) _ hNear
      exact hq1 (sub_eq_zero.mpr hq2.2)
    exact sub_eq_zero.mp hZero

private theorem isClosed_warsawArc : IsClosed warsawArc := by
  have hEq : warsawArc =
      (({(0 : ℝ)} ×ˢ Icc (-2 : ℝ) (-1)) ∪ (Icc (0 : ℝ) 1 ×ˢ {(-2 : ℝ)})) ∪
      ({(1 : ℝ)} ×ˢ Icc (-2 : ℝ) 0) := by
    ext ⟨x, y⟩
    simp [warsawArc, or_assoc]
  rw [hEq]
  exact ((isClosed_singleton.prod isClosed_Icc).union
    (isClosed_Icc.prod isClosed_singleton)).union (isClosed_singleton.prod isClosed_Icc)

/-- The Warsaw circle subset `warsawCircleSet` is compact in `ℝ × ℝ`. -/
theorem isCompact_warsawCircleSet : IsCompact warsawCircleSet := by
  have hClosed : IsClosed warsawCircleSet :=
    isClosed_warsawSineCurve_union_limit.union isClosed_warsawArc
  have hSub : warsawCircleSet ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 1 := by
    rintro ⟨x, y⟩ ((⟨⟨hx0, hx1⟩, hy⟩ | ⟨rfl, hy1, hy2⟩) |
      (⟨rfl, hy1, hy2⟩ | ⟨hx, rfl⟩ | ⟨rfl, hy1, hy2⟩))
    · dsimp at hx0 hx1 hy
      exact ⟨⟨hx0.le, hx1⟩, by linarith [Real.neg_one_le_sin (Real.pi / x)],
        hy ▸ Real.sin_le_one _⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, by linarith, hy2⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, hy1, by linarith⟩
    · exact ⟨hx, by norm_num, by norm_num⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hy1, by linarith⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hClosed hSub

/-- `WarsawCircle` is a compact topological space. -/
instance instCompactSpaceWarsawCircle : CompactSpace WarsawCircle :=
  isCompact_iff_compactSpace.mp isCompact_warsawCircleSet

/-- Explicit piecewise-linear parametrization of the closing polygonal arc `warsawArc` from
`(0, -1)` at `t = 0` to `(1, 0)` at `t = 1`. -/
private def warsawArcPathFun (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 3 then (0, -1 - 3 * t)
  else if t ≤ 2 / 3 then (3 * t - 1, -2)
  else (1, 6 * t - 6)

private theorem warsawArcPathFun_def (t : ℝ) :
    warsawArcPathFun t =
      if t ≤ 1 / 3 then (0, -1 - 3 * t)
      else if t ≤ 2 / 3 then (3 * t - 1, -2)
      else (1, 6 * t - 6) :=
  rfl

private theorem continuous_warsawArcPathFun : Continuous warsawArcPathFun := by
  change Continuous fun t : ℝ ↦
    if t ≤ 1 / 3 then (0, -1 - 3 * t)
    else if t ≤ 2 / 3 then (3 * t - 1, -2)
    else (1, 6 * t - 6)
  refine Continuous.if_le (continuous_const.prodMk (by fun_prop))
    (Continuous.if_le ((by fun_prop : Continuous fun t : ℝ ↦ 3 * t - 1).prodMk continuous_const)
      (continuous_const.prodMk (by fun_prop)) continuous_id continuous_const fun t ht ↦ by
        ext <;> dsimp <;> linarith)
    continuous_id continuous_const fun t ht ↦ by
      have hle : t ≤ 2 / 3 := by linarith
      simp only [hle, ↓reduceIte]
      ext <;> dsimp <;> linarith

private theorem warsawArcPathFun_mem_arc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    warsawArcPathFun t ∈ warsawArc := by
  rw [warsawArcPathFun_def]
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, by constructor <;> linarith⟩
  · exact Or.inr (Or.inl ⟨by constructor <;> linarith, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, by constructor <;> linarith⟩)

private theorem warsawArcPathFun_not_mem_closedPart {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    warsawArcPathFun t ∉ warsawSineCurve ∪ warsawLimitSegment := by
  rw [warsawArcPathFun_def]
  split_ifs with h1 h2
  · rintro (⟨⟨hx, _⟩, _⟩ | ⟨_, hy, _⟩) <;> dsimp at * <;> linarith
  · rintro (⟨_, hy⟩ | ⟨hx, _⟩)
    · dsimp at hy
      have hle : -1 ≤ Real.sin (Real.pi / (3 * t - 1)) := Real.neg_one_le_sin _
      linarith
    · dsimp at hx; linarith
  · rintro (⟨_, hy⟩ | ⟨hx, _⟩)
    · dsimp at hy
      rw [div_one, Real.sin_pi] at hy
      linarith
    · dsimp at hx; linarith

private theorem warsawArcPathFun_injOn : Set.InjOn warsawArcPathFun (Ioo (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [warsawArcPathFun_def, warsawArcPathFun_def] at heq
  split_ifs at heq with h1 h2 h3 h4 <;>
    rcases Prod.mk.inj heq with ⟨hx, hy⟩ <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

/-- Globally continuous polynomial inverse to `warsawArcPathFun` on `warsawArc`. -/
private def warsawArcParam (p : ℝ × ℝ) : ℝ :=
  (1 + p.1) / 3 - (1 - p.1) * (p.2 + 2) / 3 + p.1 * (p.2 + 2) / 6

private theorem warsawArcParam_def (p : ℝ × ℝ) :
    warsawArcParam p = (1 + p.1) / 3 - (1 - p.1) * (p.2 + 2) / 3 + p.1 * (p.2 + 2) / 6 :=
  rfl

private theorem continuous_warsawArcParam : Continuous warsawArcParam := by
  change Continuous fun p : ℝ × ℝ ↦
    (1 + p.1) / 3 - (1 - p.1) * (p.2 + 2) / 3 + p.1 * (p.2 + 2) / 6
  fun_prop

private theorem warsawArcParam_warsawArcPathFun {t : ℝ} :
    warsawArcParam (warsawArcPathFun t) = t := by
  rw [warsawArcParam_def, warsawArcPathFun_def]
  split_ifs <;> dsimp <;> ring

private theorem warsawArcParam_mem_Icc {p : ℝ × ℝ} (hp : p ∈ warsawArc) :
    warsawArcParam p ∈ Icc (0 : ℝ) 1 := by
  rcases hp with ⟨h1, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, h2⟩ | ⟨h1, hy1, hy2⟩
  · simp only [warsawArcParam, h1]; constructor <;> linarith
  · simp only [warsawArcParam, h2]; constructor <;> linarith
  · simp only [warsawArcParam, h1]; constructor <;> linarith

private theorem warsawArcPathFun_warsawArcParam {p : ℝ × ℝ} (hp : p ∈ warsawArc) :
    warsawArcPathFun (warsawArcParam p) = p := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨rfl, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, rfl⟩ | ⟨rfl, hy1, hy2⟩
  · have hval : warsawArcParam (0, y) = (-1 - y) / 3 := by
      simp only [warsawArcParam]; ring
    have hle : (-1 - y) / 3 ≤ 1 / 3 := by linarith
    simp only [hval, warsawArcPathFun, hle, ↓reduceIte]
    exact Prod.ext rfl (by linarith)
  · have hval : warsawArcParam (x, -2) = (1 + x) / 3 := by simp [warsawArcParam]
    rw [hval]
    rcases eq_or_lt_of_le hx1 with rfl | hx_pos
    · norm_num [warsawArcPathFun]
    · have hgt : ¬ (1 + x) / 3 ≤ 1 / 3 := by linarith
      have hle : (1 + x) / 3 ≤ 2 / 3 := by linarith
      simp only [warsawArcPathFun, hgt, hle, ↓reduceIte]
      exact Prod.ext (by linarith) rfl
  · have hval : warsawArcParam (1, y) = (y + 6) / 6 := by
      simp only [warsawArcParam]; ring
    rw [hval]
    rcases eq_or_lt_of_le hy1 with rfl | hy_gt
    · norm_num [warsawArcPathFun]
    · have h1 : ¬ (y + 6) / 6 ≤ 1 / 3 := by linarith
      have h2 : ¬ (y + 6) / 6 ≤ 2 / 3 := by linarith
      simp only [warsawArcPathFun, h1, h2, ↓reduceIte]
      exact Prod.ext rfl (by linarith)

private theorem warsawArcParam_mem_Ioo_of_not_closedPart {y : WarsawCircle}
    (hy : y ∉ warsawClosedPart) : warsawArcParam y.val ∈ Ioo (0 : ℝ) 1 := by
  have harc : y.val ∈ warsawArc := by
    rcases y.property with (h | h) | h
    · exact absurd (Or.inl h) hy
    · exact absurd (Or.inr h) hy
    · exact h
  have hIcc := warsawArcParam_mem_Icc harc
  refine ⟨lt_of_le_of_ne hIcc.1 fun h0 ↦ hy ?_, lt_of_le_of_ne hIcc.2 fun h1 ↦ hy ?_⟩
  · have hyEq : y.val = (0, -1) := by
      rw [← warsawArcPathFun_warsawArcParam harc, ← h0]; norm_num [warsawArcPathFun]
    exact Or.inr (by rw [hyEq]; exact ⟨rfl, by norm_num, by norm_num⟩)
  · have hyEq : y.val = (1, 0) := by
      rw [← warsawArcPathFun_warsawArcParam harc, h1]; norm_num [warsawArcPathFun]
    exact Or.inl (by rw [hyEq]; exact ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)

private theorem circle_exp_two_pi_eq_iff {s t : ℝ} :
    Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) ↔ ∃ n : ℤ, s - t = n := by
  constructor
  · intro hexp
    have hcexp : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      simpa [Circle.coe_exp] using congrArg Subtype.val hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at hcexp
    rcases hcexp with ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at him
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    exact ⟨n, mul_left_cancel₀ hpi (by linarith)⟩
  · rintro ⟨n, hn⟩
    apply Subtype.ext
    simp only [Circle.coe_exp]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    have hs : s = t + n := by linarith
    rw [hs]
    push_cast
    ring

private def warsawToCircle (y : WarsawCircle) : Circle :=
  let _ := Classical.propDecidable (y ∈ warsawClosedPart)
  if y ∈ warsawClosedPart then 1 else Circle.exp (2 * Real.pi * warsawArcParam y.val)

private theorem warsawToCircle_eq_exp_of_mem_arc {y : WarsawCircle} (hy : y.val ∈ warsawArc) :
    warsawToCircle y = Circle.exp (2 * Real.pi * warsawArcParam y.val) := by
  dsimp only [warsawToCircle]
  split_ifs with hC
  · have hInt : y.val = (0, -1) ∨ y.val = (1, 0) := by
      rcases y with ⟨⟨x, b⟩, _⟩
      rcases hy with ⟨rfl, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, rfl⟩ | ⟨rfl, hy1, hy2⟩
      · rcases hC with ⟨⟨hx0, _⟩, _⟩ | ⟨_, hb1, _⟩
        · linarith
        · left; exact Prod.ext rfl (by dsimp at hb1; linarith)
      · rcases hC with ⟨_, hb⟩ | ⟨_, hb1, _⟩
        · have hsin := Real.neg_one_le_sin (Real.pi / x)
          dsimp at hb; linarith
        · dsimp at hb1; linarith
      · rcases hC with ⟨_, hb⟩ | ⟨hx0, _⟩
        · dsimp at hb; rw [div_one, Real.sin_pi] at hb
          right; exact Prod.ext rfl (by linarith)
        · dsimp at hx0; linarith
    rcases hInt with h0 | h1
    · rw [h0]; norm_num [warsawArcParam]
    · rw [h1]
      have hP : warsawArcParam (1, 0) = 1 := by norm_num [warsawArcParam]
      rw [hP, mul_one]
      apply Subtype.ext
      simp
  · rfl

private theorem continuous_warsawToCircle : Continuous warsawToCircle := by
  have hClosedS : IsClosed warsawClosedPart :=
    isClosed_warsawSineCurve_union_limit.preimage continuous_subtypeVal
  have hClosedA : IsClosed {y : WarsawCircle | y.val ∈ warsawArc} :=
    isClosed_warsawArc.preimage continuous_subtypeVal
  have hCov : warsawClosedPart ∪ {y : WarsawCircle | y.val ∈ warsawArc} = univ := by
    ext y
    simp only [mem_union, mem_warsawClosedPart_iff, mem_ofPred_eq, mem_univ, iff_true]
    rcases y.property with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hOnS : ContinuousOn warsawToCircle warsawClosedPart :=
    (continuousOn_const (c := (1 : Circle))).congr fun y hy ↦ by simp [warsawToCircle, hy]
  have hOnA : ContinuousOn warsawToCircle {y : WarsawCircle | y.val ∈ warsawArc} := by
    have hC : Continuous (fun y : WarsawCircle ↦ Circle.exp (2 * Real.pi * warsawArcParam y.val)) :=
      Circle.exp.continuous.comp
        (continuous_const.mul (continuous_warsawArcParam.comp continuous_subtypeVal))
    exact hC.continuousOn.congr fun y hy ↦ warsawToCircle_eq_exp_of_mem_arc hy
  rw [← continuousOn_univ, ← hCov]
  exact hOnS.union_of_isClosed hOnA hClosedS hClosedA

private theorem warsawToCircle_respects_setoid (a b : WarsawCircle)
    (h : warsawCollapseSetoid.r a b) : warsawToCircle a = warsawToCircle b := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  · simp [warsawToCircle, ha, hb]

private def warsawQuotientToCircle : Quotient warsawCollapseSetoid → Circle :=
  Quotient.lift warsawToCircle warsawToCircle_respects_setoid

private theorem warsawQuotientToCircle_bijective :
    Function.Bijective warsawQuotientToCircle := by
  constructor
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun y₁ y₂ heq ↦ ?_) heq
    change warsawToCircle y₁ = warsawToCircle y₂ at heq
    by_cases h1 : y₁ ∈ warsawClosedPart <;> by_cases h2 : y₂ ∈ warsawClosedPart
    · exact Quotient.sound (Or.inr ⟨h1, h2⟩)
    · exfalso
      simp only [warsawToCircle, h1, h2, ↓reduceIte] at heq
      have hIoo := warsawArcParam_mem_Ioo_of_not_closedPart h2
      have h0 : Circle.exp (2 * Real.pi * 0) =
        Circle.exp (2 * Real.pi * warsawArcParam y₂.val) := by
        simpa using heq
      rcases circle_exp_two_pi_eq_iff.mp h0 with ⟨n, hn⟩
      have hlt1 : (-1 : ℝ) < (n : ℝ) := by linarith [hIoo.2]
      have hlt2 : (n : ℝ) < 0 := by linarith [hIoo.1]
      have h1Z : (-1 : ℤ) < n := by exact_mod_cast hlt1
      have h2Z : n < (0 : ℤ) := by exact_mod_cast hlt2
      omega
    · exfalso
      simp only [warsawToCircle, h1, h2, ↓reduceIte] at heq
      have hIoo := warsawArcParam_mem_Ioo_of_not_closedPart h1
      have h0 : Circle.exp (2 * Real.pi * warsawArcParam y₁.val) =
        Circle.exp (2 * Real.pi * 0) := by
        simpa using heq
      rcases circle_exp_two_pi_eq_iff.mp h0 with ⟨n, hn⟩
      have hlt1 : (0 : ℝ) < (n : ℝ) := by linarith [hIoo.1]
      have hlt2 : (n : ℝ) < 1 := by linarith [hIoo.2]
      have h1Z : (0 : ℤ) < n := by exact_mod_cast hlt1
      have h2Z : n < (1 : ℤ) := by exact_mod_cast hlt2
      omega
    · simp only [warsawToCircle, h1, h2, ↓reduceIte] at heq
      have hIoo1 := warsawArcParam_mem_Ioo_of_not_closedPart h1
      have hIoo2 := warsawArcParam_mem_Ioo_of_not_closedPart h2
      rcases circle_exp_two_pi_eq_iff.mp heq with ⟨n, hn⟩
      have hlt1 : (-1 : ℝ) < (n : ℝ) := by linarith [hIoo1.1, hIoo2.2]
      have hlt2 : (n : ℝ) < 1 := by linarith [hIoo1.2, hIoo2.1]
      have h1Z : (-1 : ℤ) < n := by exact_mod_cast hlt1
      have h2Z : n < (1 : ℤ) := by exact_mod_cast hlt2
      have hn0 : n = 0 := by omega
      have hPeq : warsawArcParam y₁.val = warsawArcParam y₂.val := by
        rw [hn0, Int.cast_zero] at hn; linarith
      have harc1 : y₁.val ∈ warsawArc := by
        rcases y₁.property with (h | h) | h
        · exact absurd (Or.inl h) h1
        · exact absurd (Or.inr h) h1
        · exact h
      have harc2 : y₂.val ∈ warsawArc := by
        rcases y₂.property with (h | h) | h
        · exact absurd (Or.inl h) h2
        · exact absurd (Or.inr h) h2
        · exact h
      have hyEq : y₁ = y₂ := Subtype.ext <| by
        rw [← warsawArcPathFun_warsawArcParam harc1, ← warsawArcPathFun_warsawArcParam harc2, hPeq]
      rw [hyEq]
  · intro z
    by_cases hz : z = 1
    · refine ⟨Quotient.mk warsawCollapseSetoid
        ⟨(0, -1), Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)⟩, ?_⟩
      subst hz
      have hp0 : (⟨(0, -1), Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)⟩ : WarsawCircle) ∈
          warsawClosedPart := Or.inr ⟨rfl, by norm_num, by norm_num⟩
      simp [warsawQuotientToCircle, warsawToCircle, hp0]
    · set θ : ℝ := Complex.arg (z : ℂ)
      set t : ℝ := if 0 < θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
      have hpi : 0 < Real.pi := Real.pi_pos
      have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg (z : ℂ)
      have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi (z : ℂ)
      have hθ_ne : θ ≠ 0 := by
        intro h0
        apply hz
        apply Subtype.ext
        have hce : Circle.exp θ = z := by
          apply Subtype.ext; simp [θ]
        rw [← hce, h0]; simp
      have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := by
        dsimp only [t]
        split_ifs with hpos
        · exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
        · have hneg : θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hθ_ne
          exact ⟨div_pos (by linarith) (by positivity),
            (div_lt_one (by positivity)).mpr (by linarith)⟩
      set y : WarsawCircle := ⟨warsawArcPathFun t,
        Or.inr (warsawArcPathFun_mem_arc ht_Ioo.1.le ht_Ioo.2.le)⟩
      refine ⟨Quotient.mk warsawCollapseSetoid y, ?_⟩
      have hnot : y ∉ warsawClosedPart := warsawArcPathFun_not_mem_closedPart ht_Ioo.1 ht_Ioo.2
      simp only [warsawQuotientToCircle, Quotient.lift_mk, warsawToCircle, hnot, ↓reduceIte, y,
        warsawArcParam_warsawArcPathFun]
      have hArg : Circle.exp (2 * Real.pi * t) = Circle.exp θ := by
        rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [hpi.ne']]
        rw [circle_exp_two_pi_eq_iff]
        dsimp only [t]
        split_ifs
        · exact ⟨0, by ring⟩
        · refine ⟨1, ?_⟩
          have hpi2 : (2 * Real.pi) ≠ 0 := by positivity
          field_simp [hpi2]
          ring
      rw [hArg]
      apply Subtype.ext
      simp [θ]

/-- Explicit homeomorphism $W / S \simeq_t S^1$ between the Warsaw circle with its closed
topologist's sine curve collapsed and the unit circle. -/
def warsawQuotientHomeomorphCircle : Quotient warsawCollapseSetoid ≃ₜ Circle :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective warsawQuotientToCircle warsawQuotientToCircle_bijective)
    (continuous_quot_lift _ continuous_warsawToCircle))

/-- `warsawQuotientHomeomorphCircle` maps every point of the collapsed closed topologist's sine
curve `warsawClosedPart` to `1 : Circle`. -/
@[simp]
theorem warsawQuotientHomeomorphCircle_mk_of_mem {y : WarsawCircle} (hy : y ∈ warsawClosedPart) :
    warsawQuotientHomeomorphCircle (Quotient.mk warsawCollapseSetoid y) = 1 := by
  change warsawToCircle y = 1
  simp [warsawToCircle, hy]

private theorem eq_of_mem_warsawClosedPart_of_lift {h : Quotient warsawCollapseSetoid ≃ₜ Circle}
    {g : WarsawCircle → ℝ} (hgCont : Continuous g)
    (hgLift : ∀ y : WarsawCircle, Circle.exp (2 * Real.pi * g y) = h (Quotient.mk _ y))
    {p0 p1 : WarsawCircle} (hp0 : p0 ∈ warsawClosedPart) (hp1 : p1 ∈ warsawClosedPart) :
    g p0 = g p1 := by
  have hZ : ∀ y ∈ warsawClosedPart, ∃ n : ℤ, g y - g p0 = n := by
    intro y hy
    have hq : Quotient.mk warsawCollapseSetoid y = Quotient.mk warsawCollapseSetoid p0 :=
      Quotient.sound (Or.inr ⟨hy, hp0⟩)
    exact circle_exp_two_pi_eq_iff.mp (by rw [hgLift y, hgLift p0, hq])
  have hDiff : Continuous (fun y : WarsawCircle ↦ g y - g p0) := hgCont.sub continuous_const
  have hConnImg : IsPreconnected ((fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart) :=
    isConnected_warsawClosedPart.isPreconnected.image _ hDiff.continuousOn
  have hSub : (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart ⊆
      Set.range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨y, hy, rfl⟩; rcases hZ y hy with ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  have hDisj : ∀ a ∈ (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart,
      ∀ b ∈ (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart, a = b := by
    intro a ha b hb
    rcases hSub ha with ⟨m, rfl⟩
    rcases hSub hb with ⟨n, rfl⟩
    by_contra hne
    have hneZ : m ≠ n := fun hmn ↦ hne (congrArg Int.cast hmn)
    have h1 : (m : ℝ) ∈ (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart ∩
        Metric.ball (m : ℝ) (1 / 2) := ⟨ha, by simp⟩
    have h2 : (n : ℝ) ∈ (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart ∩
        (Metric.closedBall (m : ℝ) (1 / 2))ᶜ := by
      refine ⟨hb, ?_⟩
      simp only [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le]
      have hge : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
        have : (1 : ℤ) ≤ |n - m| := Int.one_le_abs (sub_ne_zero.mpr hneZ.symm)
        exact_mod_cast this
      linarith
    have hCov : (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart ⊆
        Metric.ball (m : ℝ) (1 / 2) ∪ (Metric.closedBall (m : ℝ) (1 / 2))ᶜ := by
      intro x hx
      rcases hSub hx with ⟨k, rfl⟩
      by_cases hkm : k = m
      · subst hkm; exact Or.inl (by simp)
      · refine Or.inr ?_
        simp only [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le]
        have : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.mpr hkm)
        have hge : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by exact_mod_cast this
        linarith
    rcases hConnImg _ _ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hCov
      ⟨m, h1⟩ ⟨n, h2⟩ with ⟨x, _, hx1, hx2⟩
    exact hx2 (Metric.ball_subset_closedBall hx1)
  have h0 : (0 : ℝ) ∈ (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart :=
    ⟨p0, hp0, sub_self _⟩
  have h1 : g p1 - g p0 ∈ (fun y : WarsawCircle ↦ g y - g p0) '' warsawClosedPart :=
    ⟨p1, hp1, rfl⟩
  linarith [hDisj _ h0 _ h1]

private theorem not_continuous_injOn_Ioo_eq_endpoints {γ : ℝ → ℝ} (hCont : Continuous γ)
    (h01 : γ 0 = γ 1) (hInj : Set.InjOn γ (Ioo (0 : ℝ) 1)) (hHalf : γ (1 / 2) ≠ γ 0) : False := by
  have aux : ∀ {ψ : ℝ → ℝ}, Continuous ψ → ψ 0 = ψ 1 → Set.InjOn ψ (Ioo (0 : ℝ) 1) →
      ψ (1 / 2) < ψ 0 → False := by
    intro ψ hC hEq hI hlt
    set v : ℝ := (ψ (1 / 2) + ψ 0) / 2
    have hv1 : v ∈ Ioo (ψ (1 / 2)) (ψ 0) := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
    have hv2 : v ∈ Ioo (ψ (1 / 2)) (ψ 1) := hEq ▸ hv1
    rcases intermediate_value_Icc' (by norm_num) hC.continuousOn ⟨hv1.1.le, hv1.2.le⟩ with
      ⟨t₁, ⟨ht1_0, ht1_h⟩, hψt1⟩
    rcases intermediate_value_Icc (by norm_num) hC.continuousOn ⟨hv2.1.le, hv2.2.le⟩ with
      ⟨t₂, ⟨ht2_h, ht2_1⟩, hψt2⟩
    have ht1_pos : 0 < t₁ :=
      lt_of_le_of_ne ht1_0 (fun h0 ↦ by rw [← h0] at hψt1; linarith [hv1.2])
    have ht1_lt : t₁ < 1 / 2 :=
      lt_of_le_of_ne ht1_h (fun hh ↦ by rw [hh] at hψt1; linarith [hv1.1])
    have ht2_gt : 1 / 2 < t₂ :=
      lt_of_le_of_ne ht2_h (fun hh ↦ by rw [← hh] at hψt2; linarith [hv2.1])
    have ht2_lt : t₂ < 1 :=
      lt_of_le_of_ne ht2_1 (fun h1 ↦ by rw [h1] at hψt2; linarith [hv2.2])
    have hEqT : t₁ = t₂ := hI ⟨ht1_pos, by linarith⟩ ⟨by linarith, ht2_lt⟩ (hψt1.trans hψt2.symm)
    linarith
  rcases lt_or_gt_of_ne hHalf with hlt | hgt
  · exact aux hCont h01 hInj hlt
  · exact aux hCont.neg (congrArg Neg.neg h01)
      (fun a ha b hb hab ↦ hInj ha hb (neg_inj.mp hab)) (neg_lt_neg hgt)

/-- For any homeomorphism `h : Quotient warsawCollapseSetoid ≃ₜ Circle`, the induced Warsaw circle
quotient map $W \to W / S \simeq S^1$ admits no continuous lift along the exponential covering map
$t \mapsto e^{2\pi i t} \colon \mathbb{R} \to S^1$. -/
theorem warsawCircle_quotient_no_lift (h : Quotient warsawCollapseSetoid ≃ₜ Circle) :
    ¬ ∃ g : WarsawCircle → ℝ, Continuous g ∧
      ∀ y : WarsawCircle, Circle.exp (2 * Real.pi * g y) = h (Quotient.mk _ y) := by
  rintro ⟨g, hgCont, hgLift⟩
  set p0 : WarsawCircle := ⟨(0, -1), Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)⟩
  set p1 : WarsawCircle := ⟨(1, 0), Or.inl (Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [Real.sin_pi]⟩)⟩
  have hp0 : p0 ∈ warsawClosedPart := Or.inr ⟨rfl, by norm_num, by norm_num⟩
  have hp1 : p1 ∈ warsawClosedPart := Or.inl ⟨⟨by norm_num, le_rfl⟩, by simp [p1, Real.sin_pi]⟩
  have hEqVal : g p0 = g p1 := eq_of_mem_warsawClosedPart_of_lift hgCont hgLift hp0 hp1
  let γ : ℝ → ℝ := fun t ↦
    g ⟨warsawArcPathFun (max 0 (min 1 t)),
      Or.inr (warsawArcPathFun_mem_arc (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)))⟩
  have hγCont : Continuous γ := by
    refine hgCont.comp (Continuous.subtype_mk ?_ _)
    exact continuous_warsawArcPathFun.comp
      (continuous_const.max (continuous_const.min continuous_id))
  have hγ_eq : ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      γ t = g ⟨warsawArcPathFun t, Or.inr (warsawArcPathFun_mem_arc ht0 ht1)⟩ := by
    intro t ht0 ht1
    have hclamp : max (0 : ℝ) (min 1 t) = t := by
      rw [min_eq_right ht1, max_eq_right ht0]
    simp only [γ, hclamp]
  have hγ0 : γ 0 = g p0 := by
    rw [hγ_eq le_rfl zero_le_one]
    congr 1; apply Subtype.ext
    norm_num [warsawArcPathFun, p0]
  have hγ1 : γ 1 = g p1 := by
    rw [hγ_eq zero_le_one le_rfl]
    congr 1; apply Subtype.ext
    norm_num [warsawArcPathFun, p1]
  have hγ01 : γ 0 = γ 1 := by rw [hγ0, hγ1, hEqVal]
  have hγ_inj : Set.InjOn γ (Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [hγ_eq ht₁.1.le ht₁.2.le, hγ_eq ht₂.1.le ht₂.2.le] at heq
    have hLift := congrArg (fun r ↦ Circle.exp (2 * Real.pi * r)) heq
    rw [hgLift, hgLift] at hLift
    rcases Quotient.exact (h.injective hLift) with heqSub | ⟨hbad, _⟩
    · exact warsawArcPathFun_injOn ht₁ ht₂ (congrArg Subtype.val heqSub)
    · exact absurd hbad (warsawArcPathFun_not_mem_closedPart ht₁.1 ht₁.2)
  have hγ_half_ne : γ (1 / 2) ≠ γ 0 := by
    intro heq
    rw [hγ_eq (by norm_num) (by norm_num), hγ0] at heq
    have hLift := congrArg (fun r ↦ Circle.exp (2 * Real.pi * r)) heq
    rw [hgLift, hgLift] at hLift
    have hnot : (⟨warsawArcPathFun (1 / 2), Or.inr (warsawArcPathFun_mem_arc (by norm_num)
        (by norm_num))⟩ : WarsawCircle) ∉ warsawClosedPart :=
      warsawArcPathFun_not_mem_closedPart (by norm_num) (by norm_num)
    rcases Quotient.exact (h.injective hLift) with heqSub | ⟨hbad, _⟩
    · exact hnot (heqSub.symm ▸ hp0)
    · exact hnot hbad
  exact not_continuous_injOn_Ioo_eq_endpoints hγCont hγ01 hγ_inj hγ_half_ne

/-- Unconditional non-lifting witness on the Warsaw circle: the explicit continuous quotient map
`warsawQuotientHomeomorphCircle ∘ Quotient.mk` from `WarsawCircle` to `Circle` admits no continuous
lift along `t ↦ Circle.exp (2 * π * t)`. -/
theorem warsawCircle_exists_no_lift :
    ∃ q : C(WarsawCircle, Circle),
      ¬ ∃ g : C(WarsawCircle, ℝ), ∀ y : WarsawCircle, Circle.exp (2 * Real.pi * g y) = q y := by
  refine ⟨⟨fun y ↦ warsawQuotientHomeomorphCircle (Quotient.mk _ y),
    warsawQuotientHomeomorphCircle.continuous.comp continuous_quot_mk⟩, ?_⟩
  rintro ⟨g, hg⟩
  exact warsawCircle_quotient_no_lift warsawQuotientHomeomorphCircle ⟨g, g.continuous, hg⟩

/-- Positive contrast witness: on the unit interval `unitInterval` (which is both simply connected
and locally path-connected), every continuous map `f : C(unitInterval, Circle)` admits a continuous
lift to `ℝ` along `t ↦ Circle.exp (2 * π * t)`. -/
theorem unitInterval_lift_circle_exp (f : C(unitInterval, Circle)) :
    ∃ g : unitInterval → ℝ, Continuous g ∧
      ∀ t : unitInterval, Circle.exp (2 * Real.pi * g t) = f t := by
  have hSurj : Function.Surjective Circle.exp := by
    intro z
    refine ⟨Complex.arg (z : ℂ), ?_⟩
    apply Subtype.ext
    simp
  obtain ⟨r₀, hr₀⟩ := hSurj (f 0)
  obtain ⟨g₀, hg₀_lift, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts f r₀ hr₀.symm
  refine ⟨fun t ↦ g₀ t / (2 * Real.pi), g₀.continuous.div_const _, fun t ↦ ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi]
  exact congrFun hg₀_lift t

end TauCeti
