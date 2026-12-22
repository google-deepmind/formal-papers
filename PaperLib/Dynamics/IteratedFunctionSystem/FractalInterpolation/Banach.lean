module

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Banach-Valued Univariate Fractal Interpolation Functions and Sheared Graph Spaces

Generalizes `PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate` from
real-valued ordinates to an arbitrary real Banach space $E$, and develops the sheared graph metric
space $d_*$ on $[a, b] \times E$ where affine-vertical fractal interpolation branch maps contract
without Lipschitz assumptions on the vertical perturbations $V_i$:

1. **Banach-valued univariate FIFs**: boundary linear interpolant
   `Dynamics.fifBanachBoundaryInterp`, endpoint join-up condition
   `Dynamics.IsBanachFIFEndpointJoined`, Read–Bajraktarević compatibility bridge
   `Dynamics.isRBCompatible_univariateBanachFIF`, existence and uniqueness
   `Dynamics.univariateBanachFIF`, subinterval functional equations, planar graph invariance on
   $\mathbb{R} \times E$ and `Dynamics.WeightedSkewProd ℝ E θ`, and non-degenerate two-subinterval
   witnesses in `EuclideanSpace ℝ (Fin 2)`.
2. **Sheared graph metric spaces and strict branch contractions**: the metric wrapper
   `Dynamics.ShearedGraphSpace a b h` carrying the sheared distance
   `Dynamics.shearedDist q₁ q₂ = dist t₁ t₂ + dist (z₁ - h t₁) (z₂ - h t₂)`, the
   `(2, 1)`-bi-Lipschitz shearing equivalence `Dynamics.ShearedGraphSpace.shearEquiv` and
   homeomorphism `Dynamics.ShearedGraphSpace.shearHomeomorph`, completeness
   `Dynamics.ShearedGraphSpace.instCompleteSpace`, the underlying-pair homeomorphism
   `Dynamics.ShearedGraphSpace.toProdHomeomorph` when $h$ is continuous, the quantitative
   `(2 + L, max 1 L)`-bi-Lipschitz equivalence `Dynamics.ShearedGraphSpace.biLipschitzWith_toProd`
   when $h$ is $L$-Lipschitz, and the branch contraction theorem
   `Dynamics.contractingWith_shearedFIFBranch` with factor $\max(a_i, |\alpha_i|) < 1$ and
   sheared-metric attractor identification `Dynamics.shearedBanachFIFAttractor_eq`.

## Main declarations

- `Dynamics.fifBanachBoundaryInterp`, `Dynamics.IsBanachFIFEndpointJoined`,
  `Dynamics.isRBCompatible_univariateBanachFIF`, `Dynamics.rbOperator_univariateBanachFIF_node`.
- `Dynamics.univariateBanachFIF`, `Dynamics.continuousOn_univariateBanachFIF`,
  `Dynamics.univariateBanachFIF_node`, `Dynamics.univariateBanachFIF_fifSubMap_eq`,
  `Dynamics.univariateBanachFIF_functional_eq`, `Dynamics.eqOn_univariateBanachFIF_iff`,
  `Dynamics.univariateBanachFIFGraph`, `Dynamics.iUnion_rbSkewMap_univariateBanachFIFGraph_eq`,
  `Dynamics.univariateBanachGraphCompacts_eq_attractor`,
  `Dynamics.toProd_image_attractor_eq_univariateBanachFIFGraph`.
- `Dynamics.ShearedGraphSpace`, `Dynamics.shearedDist`,
  `Dynamics.ShearedGraphSpace.instMetricSpace`, `Dynamics.ShearedGraphSpace.shearEquiv`,
  `Dynamics.ShearedGraphSpace.biLipschitzWith_shearEquiv`,
  `Dynamics.ShearedGraphSpace.shearHomeomorph`, `Dynamics.ShearedGraphSpace.instCompleteSpace`,
  `Dynamics.ShearedGraphSpace.toProdHomeomorph`,
  `Dynamics.ShearedGraphSpace.biLipschitzWith_toProd`.
- `Dynamics.shearedFIFBranch`, `Dynamics.lipschitzWith_shearedFIFBranch`,
  `Dynamics.contractingWith_shearedFIFBranch`,
  `Dynamics.contractingWith_shearedFIFBranch_of_two_le`,
  `Dynamics.isHyperbolicIFS_shearedFIFBranch_of_two_le`,
  `Dynamics.shearedBanachFIFAttractor_eq`.

## References

* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section BanachUnivariateScheme

open Set

variable {M : ℕ} {E : Type*}

/-- Boundary linear interpolant $q_0 + \frac{x - p_0}{p_M - p_0} \cdot (q_M - q_0)$ in $E$
joining $(p_0, q_0)$ and $(p_M, q_M)$. -/
noncomputable def fifBanachBoundaryInterp [Add E] [Sub E] [SMul ℝ E]
    (p : Fin (M + 1) → ℝ) (q : Fin (M + 1) → E) (x : ℝ) : E :=
  q 0 + ((x - p 0) / (p (Fin.last M) - p 0)) • (q (Fin.last M) - q 0)

lemma fifBanachBoundaryInterp_def [Add E] [Sub E] [SMul ℝ E]
    (p : Fin (M + 1) → ℝ) (q : Fin (M + 1) → E) :
    fifBanachBoundaryInterp p q =
      fun x ↦ q 0 + ((x - p 0) / (p (Fin.last M) - p 0)) • (q (Fin.last M) - q 0) := rfl

lemma fifBanachBoundaryInterp_apply [Add E] [Sub E] [SMul ℝ E]
    (p : Fin (M + 1) → ℝ) (q : Fin (M + 1) → E) (x : ℝ) :
    fifBanachBoundaryInterp p q x =
      q 0 + ((x - p 0) / (p (Fin.last M) - p 0)) • (q (Fin.last M) - q 0) := rfl

/-- Continuity of `Dynamics.fifBanachBoundaryInterp p q` on $\mathbb{R}$. -/
@[fun_prop] lemma continuous_fifBanachBoundaryInterp [Add E] [Sub E] [SMul ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (p : Fin (M + 1) → ℝ) (q : Fin (M + 1) → E) :
    Continuous (fifBanachBoundaryInterp p q) := by
  rw [fifBanachBoundaryInterp_def]; fun_prop

/-- Left boundary evaluation $L_{\mathrm{lin}}(p_0) = q_0$ of
`Dynamics.fifBanachBoundaryInterp`. -/
@[simp, grind =] theorem fifBanachBoundaryInterp_zero [AddCommGroup E] [Module ℝ E]
    (p : Fin (M + 1) → ℝ) (q : Fin (M + 1) → E) :
    fifBanachBoundaryInterp p q (p 0) = q 0 := by
  simp [fifBanachBoundaryInterp_apply]

/-- Right boundary evaluation $L_{\mathrm{lin}}(p_M) = q_M$ of
`Dynamics.fifBanachBoundaryInterp`. -/
theorem fifBanachBoundaryInterp_last [AddCommGroup E] [Module ℝ E] [NeZero M]
    {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (q : Fin (M + 1) → E) :
    fifBanachBoundaryInterp p q (p (Fin.last M)) = q (Fin.last M) := by
  have hne : p (Fin.last M) - p 0 ≠ 0 := (sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos M)))).ne'
  rw [fifBanachBoundaryInterp_apply, div_self hne, one_smul, add_sub_cancel]

/-- Endpoint join-up condition $\alpha_i \cdot q_0 + V_i(p_0) = q_i$ and
$\alpha_i \cdot q_M + V_i(p_M) = q_{i+1}$ in $E$ for all $i \in \mathrm{Fin}\,M$. -/
def IsBanachFIFEndpointJoined [Add E] [SMul ℝ E] (p : Fin (M + 1) → ℝ) (q : Fin (M + 1) → E)
    (α : Fin M → ℝ) (V : Fin M → ℝ → E) : Prop :=
  (∀ i : Fin M, α i • q 0 + V i (p 0) = q i.castSucc) ∧
  (∀ i : Fin M, α i • q (Fin.last M) + V i (p (Fin.last M)) = q i.succ)

lemma isBanachFIFEndpointJoined_def [Add E] [SMul ℝ E] (p : Fin (M + 1) → ℝ) (q : Fin (M + 1) → E)
    (α : Fin M → ℝ) (V : Fin M → ℝ → E) :
    IsBanachFIFEndpointJoined p q α V =
      ((∀ i : Fin M, α i • q 0 + V i (p 0) = q i.castSucc) ∧
        (∀ i : Fin M, α i • q (Fin.last M) + V i (p (Fin.last M)) = q i.succ)) := rfl

lemma isBanachFIFEndpointJoined_iff [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E} :
    IsBanachFIFEndpointJoined p q α V ↔
      (∀ i : Fin M, α i • q 0 + V i (p 0) = q i.castSucc) ∧
      (∀ i : Fin M, α i • q (Fin.last M) + V i (p (Fin.last M)) = q i.succ) := Iff.rfl

lemma IsBanachFIFEndpointJoined.left_eq [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E}
    (h : IsBanachFIFEndpointJoined p q α V) (i : Fin M) :
    α i • q 0 + V i (p 0) = q i.castSucc := h.1 i

lemma IsBanachFIFEndpointJoined.right_eq [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E}
    (h : IsBanachFIFEndpointJoined p q α V) (i : Fin M) :
    α i • q (Fin.last M) + V i (p (Fin.last M)) = q i.succ := h.2 i

end BanachUnivariateScheme

section BanachUnivariateRBBridge

open Set

variable {M : ℕ} {E : Type*}

private lemma fifSubMap_mem_domain_aux {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M)
    {t : ℝ} (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    fifSubMap p i t ∈ Icc (p 0) (p (Fin.last M)) :=
  Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
    (image_fifSubMap_Icc hp i ▸ mem_image_of_mem _ ht)

private lemma fifSubMap_mem_subIcc_aux {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M)
    {t : ℝ} (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    fifSubMap p i t ∈ Icc (p i.castSucc) (p i.succ) :=
  image_fifSubMap_Icc hp i ▸ mem_image_of_mem _ ht

private lemma fifSubInvMap_mem_domain_aux {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc (p i.castSucc) (p i.succ)) :
    fifSubInvMap p i x ∈ Icc (p 0) (p (Fin.last M)) := by
  have hx_im : x ∈ fifSubMap p i '' Icc (p 0) (p (Fin.last M)) :=
    (image_fifSubMap_Icc hp i).symm ▸ hx
  rcases hx_im with ⟨t, ht, rfl⟩
  simpa only [fifSubInvMap_fifSubMap hp i t] using ht

private lemma rbBranch_banach_castSucc [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E}
    (hjoin : IsBanachFIFEndpointJoined p q α V) (i : Fin M) {ψ : ℝ → E} (h0 : ψ (p 0) = q 0) :
    rbBranch (fifSubInvMap p i) (α i) (V i) ψ (p i.castSucc) = q i.castSucc := by
  simp only [rbBranch_apply, rbVerticalMap_apply, fifSubInvMap_castSucc, h0]
  exact hjoin.left_eq i

private lemma rbBranch_banach_succ [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ} {q : Fin (M + 1) → E}
    {α : Fin M → ℝ} {V : Fin M → ℝ → E} (hp : StrictMono p)
    (hjoin : IsBanachFIFEndpointJoined p q α V) (i : Fin M) {ψ : ℝ → E}
    (hM : ψ (p (Fin.last M)) = q (Fin.last M)) :
    rbBranch (fifSubInvMap p i) (α i) (V i) ψ (p i.succ) = q i.succ := by
  simp only [rbBranch_apply, rbVerticalMap_apply, fifSubInvMap_succ hp i, hM]
  exact hjoin.right_eq i

private lemma rbBranch_banach_overlap [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E} (hp : StrictMono p)
    (hjoin : IsBanachFIFEndpointJoined p q α V) {ψ : ℝ → E} (h0 : ψ (p 0) = q 0)
    (hM : ψ (p (Fin.last M)) = q (Fin.last M)) {i j : Fin M} {x : ℝ}
    (hi : x ∈ Icc (p i.castSucc) (p i.succ)) (hj : x ∈ Icc (p j.castSucc) (p j.succ)) :
    rbBranch (fifSubInvMap p i) (α i) (V i) ψ x =
      rbBranch (fifSubInvMap p j) (α j) (V j) ψ x := by
  have hlt : ∀ {a b : Fin M}, a < b → x ∈ Icc (p a.castSucc) (p a.succ) →
      x ∈ Icc (p b.castSucc) (p b.succ) →
      rbBranch (fifSubInvMap p a) (α a) (V a) ψ x =
        rbBranch (fifSubInvMap p b) (α b) (V b) ψ x := by
    intro a b hab ha hb
    have hpa_le : p a.succ ≤ p b.castSucc := hp.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hab
    have hxa : x = p a.succ := le_antisymm ha.2 (hpa_le.trans hb.1)
    have hxb : x = p b.castSucc := le_antisymm (ha.2.trans hpa_le) hb.1
    rw [hxa, rbBranch_banach_succ hp hjoin a hM, hp.injective (hxa.symm.trans hxb), ← hxb,
      hxb, rbBranch_banach_castSucc hjoin b h0]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

/-- Read–Bajraktarević compatibility bridge for Barnsley's Banach-valued univariate scheme on
$[p_0, p_M]$. -/
theorem isRBCompatible_univariateBanachFIF [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero M]
    {p : Fin (M + 1) → ℝ} {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E}
    (hp : StrictMono p) (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M))))
    (hjoin : IsBanachFIFEndpointJoined p q α V) :
    IsRBCompatible (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p)
      {p 0, p (Fin.last M)} (fifBanachBoundaryInterp p q) α V := by
  have hle : p 0 ≤ p (Fin.last M) := hp.monotone (Fin.zero_le _)
  rw [isRBCompatible_iff]
  refine ⟨nonempty_Icc.mpr hle, isCompact_Icc, ?_,
    ⟨fifBanachBoundaryInterp p q, (continuous_fifBanachBoundaryInterp p q).continuousOn,
      fun _ _ ↦ rfl⟩,
    ?_, fun i ↦ (continuous_fifSubMap p i).continuousOn,
    fun i ↦ (continuous_fifSubInvMap p i).continuousOn,
    fun i u _ ↦ fifSubInvMap_fifSubMap hp i u, hV,
    fun _ hf _ _ _ hi hj ↦ ?_, fun _ hf i _ hr hi ↦ ?_⟩
  · rintro x (rfl | rfl); exacts [left_mem_Icc.mpr hle, right_mem_Icc.mpr hle]
  · simp_rw [image_fifSubMap_Icc hp]; exact iUnion_Icc_eq_Icc hp.monotone
  · rw [image_fifSubMap_Icc hp] at hi hj
    exact rbBranch_banach_overlap hp hjoin
      ((hf (p 0) (Or.inl rfl)).trans (fifBanachBoundaryInterp_zero p q))
      ((hf (p (Fin.last M)) (Or.inr rfl)).trans (fifBanachBoundaryInterp_last hp q)) hi hj
  · rw [image_fifSubMap_Icc hp] at hi
    have h0 := (hf (p 0) (Or.inl rfl)).trans (fifBanachBoundaryInterp_zero p q)
    have hM := (hf (p (Fin.last M)) (Or.inr rfl)).trans (fifBanachBoundaryInterp_last hp q)
    rcases hr with rfl | rfl
    · have hp_eq : p i.castSucc = p 0 := le_antisymm hi.1 (hp.monotone (Fin.zero_le _))
      rw [← hp_eq, rbBranch_banach_castSucc hjoin i h0, hp_eq, hp.injective hp_eq,
        fifBanachBoundaryInterp_zero]
    · have hp_eq : p i.succ = p (Fin.last M) := le_antisymm (hp.monotone (Fin.le_last _)) hi.2
      rw [← hp_eq, rbBranch_banach_succ hp hjoin i hM, hp_eq, hp.injective hp_eq,
        fifBanachBoundaryInterp_last hp q]

/-- On $[p_i, p_{i+1}]$, `Dynamics.rbOperator` agrees with the $i$-th Banach branch when
$\psi(p_0) = q_0$ and $\psi(p_M) = q_M$. -/
theorem rbOperator_univariateBanachFIF_eq_rbBranch [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E} (hp : StrictMono p)
    (hjoin : IsBanachFIFEndpointJoined p q α V) {ψ : ℝ → E} (h0 : ψ (p 0) = q 0)
    (hM : ψ (p (Fin.last M)) = q (Fin.last M)) {i : Fin M} {x : ℝ}
    (hx : x ∈ Icc (p i.castSucc) (p i.succ)) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V ψ x =
      rbBranch (fifSubInvMap p i) (α i) (V i) ψ x := by
  rw [rbOperator_def]
  refine Set.piecewiseCover_of_mem (fun _ _ _ hj hk ↦ ?_) ((image_fifSubMap_Icc hp i).symm ▸ hx)
  rw [image_fifSubMap_Icc hp] at hj hk
  exact rbBranch_banach_overlap hp hjoin h0 hM hj hk

/-- Evaluating `Dynamics.rbOperator` at $S_i(t)$ ($t \in [p_0, p_M]$) yields
$\alpha_i \cdot \psi(t) + V_i(t)$ when $\psi(p_0) = q_0$ and $\psi(p_M) = q_M$. -/
theorem rbOperator_univariateBanachFIF_fifSubMap [Add E] [SMul ℝ E] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E} (hp : StrictMono p)
    (hjoin : IsBanachFIFEndpointJoined p q α V) {ψ : ℝ → E} (h0 : ψ (p 0) = q 0)
    (hM : ψ (p (Fin.last M)) = q (Fin.last M)) (i : Fin M) {t : ℝ}
    (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V ψ
        (fifSubMap p i t) = α i • ψ t + V i t := by
  rw [rbOperator_univariateBanachFIF_eq_rbBranch hp hjoin h0 hM (fifSubMap_mem_subIcc_aux hp i ht)]
  simp [fifSubInvMap_fifSubMap hp i t]

/-- Node interpolation: when $\psi(p_0) = q_0$ and $\psi(p_M) = q_M$, $(K\psi)(p_k) = q_k$ for all
$k \in \{0, \dots, M\}$. -/
theorem rbOperator_univariateBanachFIF_node [Add E] [SMul ℝ E] [NeZero M] {p : Fin (M + 1) → ℝ}
    {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E} (hp : StrictMono p)
    (hjoin : IsBanachFIFEndpointJoined p q α V) {ψ : ℝ → E} (h0 : ψ (p 0) = q 0)
    (hM : ψ (p (Fin.last M)) = q (Fin.last M)) (k : Fin (M + 1)) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V ψ (p k) = q k := by
  refine k.lastCases ?_ fun i ↦ ?_
  · let iLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
    have hi_succ : iLast.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
    have hmem : p (Fin.last M) ∈ Icc (p iLast.castSucc) (p iLast.succ) := by
      rw [← hi_succ]; exact ⟨(hp iLast.castSucc_lt_succ).le, le_rfl⟩
    rw [rbOperator_univariateBanachFIF_eq_rbBranch hp hjoin h0 hM hmem, ← hi_succ,
      rbBranch_banach_succ hp hjoin iLast hM]
  · rw [rbOperator_univariateBanachFIF_eq_rbBranch hp hjoin h0 hM
        ⟨le_rfl, (hp i.castSucc_lt_succ).le⟩,
      rbBranch_banach_castSucc hjoin i h0]

end BanachUnivariateRBBridge

section BanachUnivariateFIFExistenceAndGraph

open Set TopologicalSpace BoundedContinuousFunction
open scoped NNReal

variable {M : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : Fin (M + 1) → ℝ} {q : Fin (M + 1) → E} {α : Fin M → ℝ} {V : Fin M → ℝ → E}
  (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
  (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M))))
  (hjoin : IsBanachFIFEndpointJoined p q α V)

/-- Barnsley's Banach-valued univariate fractal interpolation function $\psi : \mathbb{R} \to E$,
clamping `Dynamics.IsRBCompatible.fixedPoint` to $[p_0, p_M]$ via $\min(\max(x, p_0), p_M)$. -/
noncomputable def univariateBanachFIF (x : ℝ) : E :=
  ((isRBCompatible_univariateBanachFIF hp hV hjoin).fixedPoint hα).val
    ⟨min (max x (p 0)) (p (Fin.last M)),
      le_min (le_max_right x (p 0)) (hp.monotone (Fin.zero_le _)), min_le_right _ _⟩

lemma univariateBanachFIF_def (x : ℝ) :
    univariateBanachFIF hp hα hV hjoin x =
      ((isRBCompatible_univariateBanachFIF hp hV hjoin).fixedPoint hα).val
        ⟨min (max x (p 0)) (p (Fin.last M)),
          le_min (le_max_right x (p 0)) (hp.monotone (Fin.zero_le _)),
          min_le_right _ _⟩ := rfl

/-- On $[p_0, p_M]$, `Dynamics.univariateBanachFIF` agrees with
`Dynamics.IsRBCompatible.fif`. -/
theorem univariateBanachFIF_eq_fif {x : ℝ} (hx : x ∈ Icc (p 0) (p (Fin.last M))) :
    univariateBanachFIF hp hα hV hjoin x =
      (isRBCompatible_univariateBanachFIF hp hV hjoin).fif hα x := by
  have hclamp : (⟨min (max x (p 0)) (p (Fin.last M)),
      le_min (le_max_right x (p 0)) (hp.monotone (Fin.zero_le _)),
      min_le_right _ _⟩ : Icc (p 0) (p (Fin.last M))) = ⟨x, hx⟩ := by
    ext; simp [max_eq_left hx.1, min_eq_left hx.2]
  rw [univariateBanachFIF_def, hclamp,
    ← (isRBCompatible_univariateBanachFIF hp hV hjoin).fif_eq_fixedPoint hα hx]

/-- Global continuity of `Dynamics.univariateBanachFIF` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_univariateBanachFIF :
    Continuous (univariateBanachFIF hp hα hV hjoin) :=
  ((isRBCompatible_univariateBanachFIF hp hV hjoin).fixedPoint hα).val.continuous.comp
    (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)

/-- Continuity of `Dynamics.univariateBanachFIF` on $[p_0, p_M]$. -/
theorem continuousOn_univariateBanachFIF :
    ContinuousOn (univariateBanachFIF hp hα hV hjoin) (Icc (p 0) (p (Fin.last M))) :=
  (continuous_univariateBanachFIF hp hα hV hjoin).continuousOn

private lemma univariateBanachFIF_zero_eq :
    univariateBanachFIF hp hα hV hjoin (p 0) = q 0 := by
  rw [univariateBanachFIF_eq_fif hp hα hV hjoin (left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))),
    (isRBCompatible_univariateBanachFIF hp hV hjoin).fif_interp hα (Or.inl rfl),
    fifBanachBoundaryInterp_zero]

private lemma univariateBanachFIF_last_eq :
    univariateBanachFIF hp hα hV hjoin (p (Fin.last M)) = q (Fin.last M) := by
  rw [univariateBanachFIF_eq_fif hp hα hV hjoin (right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))),
    (isRBCompatible_univariateBanachFIF hp hV hjoin).fif_interp hα (Or.inr rfl),
    fifBanachBoundaryInterp_last hp q]

/-- On $[p_0, p_M]$, `Dynamics.univariateBanachFIF` is a fixed point of `Dynamics.rbOperator`. -/
theorem rbOperator_univariateBanachFIF_eq {x : ℝ} (hx : x ∈ Icc (p 0) (p (Fin.last M))) :
    rbOperator (Icc (p 0) (p (Fin.last M))) (fifSubMap p) (fifSubInvMap p) α V
        (univariateBanachFIF hp hα hV hjoin) x = univariateBanachFIF hp hα hV hjoin x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_Icc_eq_Icc hp.monotone).symm ▸ hx)
  rw [rbOperator_univariateBanachFIF_eq_rbBranch hp hjoin
      (univariateBanachFIF_zero_eq hp hα hV hjoin) (univariateBanachFIF_last_eq hp hα hV hjoin) hi,
    univariateBanachFIF_eq_fif hp hα hV hjoin hx,
    (isRBCompatible_univariateBanachFIF hp hV hjoin).fif_eq_on_subdomain hα i
      ((image_fifSubMap_Icc hp i).symm ▸ hi)]
  simp [univariateBanachFIF_eq_fif hp hα hV hjoin (fifSubInvMap_mem_domain_aux hp i hi)]

/-- Node interpolation: `Dynamics.univariateBanachFIF` matches $\psi(p_k) = q_k$ for all $k$. -/
@[simp] theorem univariateBanachFIF_node (k : Fin (M + 1)) :
    univariateBanachFIF hp hα hV hjoin (p k) = q k := by
  rw [← rbOperator_univariateBanachFIF_eq hp hα hV hjoin
      ⟨hp.monotone (Fin.zero_le k), hp.monotone (Fin.le_last k)⟩,
    rbOperator_univariateBanachFIF_node hp hjoin (univariateBanachFIF_zero_eq hp hα hV hjoin)
      (univariateBanachFIF_last_eq hp hα hV hjoin) k]

/-- Domain functional equation $\psi(S_i(t)) = \alpha_i \cdot \psi(t) + V_i(t)$ for
$t \in [p_0, p_M]$. -/
theorem univariateBanachFIF_fifSubMap_eq (i : Fin M) {t : ℝ}
    (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    univariateBanachFIF hp hα hV hjoin (fifSubMap p i t) =
      α i • univariateBanachFIF hp hα hV hjoin t + V i t := by
  rw [univariateBanachFIF_eq_fif hp hα hV hjoin
      ((isRBCompatible_univariateBanachFIF hp hV hjoin).domainMap_mem_domain i ht),
    univariateBanachFIF_eq_fif hp hα hV hjoin ht]
  exact (isRBCompatible_univariateBanachFIF hp hV hjoin).fif_domainMap_eq hα i ht

/-- Subinterval functional equation $\psi(t) = \alpha_i \cdot \psi(S_i^{-1}(t)) + V_i(S_i^{-1}(t))$
for $t \in [p_i, p_{i+1}]$. -/
theorem univariateBanachFIF_functional_eq (i : Fin M) {t : ℝ}
    (ht : t ∈ Icc (p i.castSucc) (p i.succ)) :
    univariateBanachFIF hp hα hV hjoin t =
      α i • univariateBanachFIF hp hα hV hjoin (fifSubInvMap p i t) +
        V i (fifSubInvMap p i t) := by
  have ht_sub : t ∈ fifSubMap p i '' Icc (p 0) (p (Fin.last M)) :=
    (image_fifSubMap_Icc hp i).symm ▸ ht
  rw [univariateBanachFIF_eq_fif hp hα hV hjoin
      ((isRBCompatible_univariateBanachFIF hp hV hjoin).subdomain_subset_domain i ht_sub),
    univariateBanachFIF_eq_fif hp hα hV hjoin (fifSubInvMap_mem_domain_aux hp i ht)]
  exact (isRBCompatible_univariateBanachFIF hp hV hjoin).fif_eq_on_subdomain hα i ht_sub

/-- Boundary-free uniqueness on $[p_0, p_M]$: any $\phi : \mathbb{R} \to E$ continuous on
$[p_0, p_M]$ satisfying $\phi(S_i(t)) = \alpha_i \cdot \phi(t) + V_i(t)$ on $[p_0, p_M]$ agrees
with `Dynamics.univariateBanachFIF`. -/
theorem eqOn_univariateBanachFIF_of_functional_eq {φ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (p 0) (p (Fin.last M))))
    (hfunc : ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
      φ (fifSubMap p i t) = α i • φ t + V i t) :
    EqOn φ (univariateBanachFIF hp hα hV hjoin) (Icc (p 0) (p (Fin.last M))) := by
  have hle : p 0 ≤ p (Fin.last M) := hp.monotone (Fin.zero_le _)
  have hlin {c : ℝ} {x y v : E} (hc : |c| < 1) (hx : x = c • x + v) (hy : y = c • y + v) :
      x = y := by
    have hne : 1 - c ≠ 0 := by linarith [(abs_lt.mp hc).2]
    have hx_sub : x - c • x = v := by nth_rw 1 [hx]; exact add_sub_cancel_left (c • x) v
    have hy_sub : y - c • y = v := by nth_rw 1 [hy]; exact add_sub_cancel_left (c • y) v
    have hsmul : (1 - c) • (x - y) = 0 := by
      calc (1 - c) • (x - y) = (x - c • x) - (y - c • y) := by
            rw [sub_smul, one_smul, smul_sub]; abel
        _ = 0 := by rw [hx_sub, hy_sub, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hne)
  have h0 : φ (p 0) = q 0 := by
    let i₀ : Fin M := ⟨0, NeZero.pos M⟩
    have hi₀ : i₀.castSucc = 0 := rfl
    have h1 := hfunc i₀ (p 0) (left_mem_Icc.mpr hle)
    rw [fifSubMap_zero p i₀, hi₀] at h1
    have hj0 : q 0 = α i₀ • q 0 + V i₀ (p 0) := by
      simpa only [hi₀] using (hjoin.left_eq i₀).symm
    exact hlin (hα.abs_lt_one i₀) h1 hj0
  have hM : φ (p (Fin.last M)) = q (Fin.last M) := by
    let iL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
    have hiL : iL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
    have h1 := hfunc iL (p (Fin.last M)) (right_mem_Icc.mpr hle)
    rw [fifSubMap_last hp iL, hiL] at h1
    have hjM : q (Fin.last M) = α iL • q (Fin.last M) + V iL (p (Fin.last M)) := by
      simpa only [hiL] using (hjoin.right_eq iL).symm
    exact hlin (hα.abs_lt_one iL) h1 hjM
  have heq_rb : EqOn φ ((isRBCompatible_univariateBanachFIF hp hV hjoin).fif hα)
      (Icc (p 0) (p (Fin.last M))) := by
    refine (isRBCompatible_univariateBanachFIF hp hV hjoin).eqOn_fif_of_functional_eq hα hφ ?_ hfunc
    rintro x (rfl | rfl)
    · exact h0.trans (fifBanachBoundaryInterp_zero p q).symm
    · exact hM.trans (fifBanachBoundaryInterp_last hp q).symm
  exact fun x hx ↦ (heq_rb hx).trans (univariateBanachFIF_eq_fif hp hα hV hjoin hx).symm

/-- Characterization of `Dynamics.univariateBanachFIF` on $[p_0, p_M]$ among maps continuous on
$[p_0, p_M]$ by $\phi(S_i(t)) = \alpha_i \cdot \phi(t) + V_i(t)$ alone. -/
theorem eqOn_univariateBanachFIF_iff {φ : ℝ → E}
    (hφ : ContinuousOn φ (Icc (p 0) (p (Fin.last M)))) :
    EqOn φ (univariateBanachFIF hp hα hV hjoin) (Icc (p 0) (p (Fin.last M))) ↔
      ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
        φ (fifSubMap p i t) = α i • φ t + V i t := by
  refine ⟨fun heq i t ht ↦ ?_, eqOn_univariateBanachFIF_of_functional_eq hp hα hV hjoin hφ⟩
  rw [heq ((isRBCompatible_univariateBanachFIF hp hV hjoin).domainMap_mem_domain i ht), heq ht,
    univariateBanachFIF_fifSubMap_eq hp hα hV hjoin i ht]

/-- Graph $G_1 := \{(t, \psi(t)) \mid t \in [p_0, p_M]\} \subseteq \mathbb{R} \times E$ of
`Dynamics.univariateBanachFIF`. -/
noncomputable def univariateBanachFIFGraph : Set (ℝ × E) :=
  (fun t : ℝ ↦ (t, univariateBanachFIF hp hα hV hjoin t)) '' Icc (p 0) (p (Fin.last M))

lemma univariateBanachFIFGraph_def :
    univariateBanachFIFGraph hp hα hV hjoin =
      (fun t : ℝ ↦ (t, univariateBanachFIF hp hα hV hjoin t)) '' Icc (p 0) (p (Fin.last M)) := rfl

lemma mem_univariateBanachFIFGraph_iff {u : ℝ × E} :
    u ∈ univariateBanachFIFGraph hp hα hV hjoin ↔
      ∃ t ∈ Icc (p 0) (p (Fin.last M)), (t, univariateBanachFIF hp hα hV hjoin t) = u :=
  mem_image _ _ _

private lemma univariateBanachFIFGraph_eq_fifGraph :
    univariateBanachFIFGraph hp hα hV hjoin =
      (isRBCompatible_univariateBanachFIF hp hV hjoin).fifGraph hα := by
  rw [univariateBanachFIFGraph_def,
    (isRBCompatible_univariateBanachFIF hp hV hjoin).fifGraph_def hα]
  exact image_congr fun _ ht ↦ Prod.ext rfl (univariateBanachFIF_eq_fif hp hα hV hjoin ht)

/-- Compactness of `Dynamics.univariateBanachFIFGraph` in $\mathbb{R} \times E$. -/
theorem isCompact_univariateBanachFIFGraph :
    IsCompact (univariateBanachFIFGraph hp hα hV hjoin) :=
  univariateBanachFIFGraph_eq_fifGraph hp hα hV hjoin ▸
    (isRBCompatible_univariateBanachFIF hp hV hjoin).isCompact_fifGraph hα

/-- Nonemptiness of `Dynamics.univariateBanachFIFGraph`. -/
theorem nonempty_univariateBanachFIFGraph :
    (univariateBanachFIFGraph hp hα hV hjoin).Nonempty :=
  univariateBanachFIFGraph_eq_fifGraph hp hα hV hjoin ▸
    (isRBCompatible_univariateBanachFIF hp hV hjoin).nonempty_fifGraph hα

/-- Self-referential skew-product union invariance
$\bigcup_{i \in \mathrm{Fin}\,M} w_i(G_1) = G_1$. -/
theorem iUnion_rbSkewMap_univariateBanachFIFGraph_eq :
    (⋃ i : Fin M,
        rbSkewMap (fifSubMap p i) (α i) (V i) '' univariateBanachFIFGraph hp hα hV hjoin) =
      univariateBanachFIFGraph hp hα hV hjoin := by
  rw [univariateBanachFIFGraph_eq_fifGraph]
  exact (isRBCompatible_univariateBanachFIF hp hV hjoin).iUnion_rbSkewMap_fifGraph_eq hα

/-- Compact graph `Dynamics.univariateBanachFIFGraph` bundled in
`TopologicalSpace.NonemptyCompacts (ℝ × E)`. -/
noncomputable def univariateBanachGraphCompacts : NonemptyCompacts (ℝ × E) :=
  ⟨⟨univariateBanachFIFGraph hp hα hV hjoin,
      isCompact_univariateBanachFIFGraph hp hα hV hjoin⟩,
    nonempty_univariateBanachFIFGraph hp hα hV hjoin⟩

lemma univariateBanachGraphCompacts_def :
    univariateBanachGraphCompacts hp hα hV hjoin =
      ⟨⟨univariateBanachFIFGraph hp hα hV hjoin,
          isCompact_univariateBanachFIFGraph hp hα hV hjoin⟩,
        nonempty_univariateBanachFIFGraph hp hα hV hjoin⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_univariateBanachGraphCompacts :
    (univariateBanachGraphCompacts hp hα hV hjoin : Set (ℝ × E)) =
      univariateBanachFIFGraph hp hα hV hjoin := rfl

private lemma univariateBanachGraphCompacts_eq_graphCompacts :
    univariateBanachGraphCompacts hp hα hV hjoin =
      (isRBCompatible_univariateBanachFIF hp hV hjoin).graphCompacts hα :=
  NonemptyCompacts.ext (univariateBanachFIFGraph_eq_fifGraph hp hα hV hjoin)

/-- Whenever a hyperbolic IFS $w$ on $\mathbb{R} \times E$ agrees pointwise with
`Dynamics.rbSkewMap (fifSubMap p i) (α i) (V i)`, `Dynamics.univariateBanachGraphCompacts` equals
`hw.attractor`. -/
theorem univariateBanachGraphCompacts_eq_attractor {w : Fin M → ℝ × E → ℝ × E}
    (hw_eq : ∀ i u, w i u = rbSkewMap (fifSubMap p i) (α i) (V i) u) (hw : IsHyperbolicIFS w) :
    univariateBanachGraphCompacts hp hα hV hjoin = hw.attractor :=
  univariateBanachGraphCompacts_eq_graphCompacts hp hα hV hjoin ▸
    (isRBCompatible_univariateBanachFIF hp hV hjoin).graphCompacts_eq_attractor hα hw_eq hw

/-- When `fun i ↦ rbSkewMap (fifSubMap p i) (α i) (V i)` is hyperbolic on $\mathbb{R} \times E$,
its attractor equals `Dynamics.univariateBanachGraphCompacts`. -/
theorem attractor_univariateBanachFIF_eq
    (hw : IsHyperbolicIFS (fun i ↦ rbSkewMap (fifSubMap p i) (α i) (V i))) :
    hw.attractor = univariateBanachGraphCompacts hp hα hV hjoin :=
  (univariateBanachGraphCompacts_eq_attractor hp hα hV hjoin (fun _ _ ↦ rfl) hw).symm

/-- Compact graph `Dynamics.univariateBanachFIFGraph` lifted to
`Dynamics.WeightedSkewProd ℝ E θ` for $\theta > 0$. -/
noncomputable def univariateBanachWeightedGraphCompacts (θ : ℝ) [Fact (0 < θ)] :
    NonemptyCompacts (WeightedSkewProd ℝ E θ) :=
  (univariateBanachGraphCompacts hp hα hV hjoin).map (WeightedSkewProd.homeomorphProd ℝ E θ).symm
    (WeightedSkewProd.homeomorphProd ℝ E θ).symm.continuous

lemma univariateBanachWeightedGraphCompacts_def (θ : ℝ) [Fact (0 < θ)] :
    univariateBanachWeightedGraphCompacts hp hα hV hjoin θ =
      (univariateBanachGraphCompacts hp hα hV hjoin).map
        (WeightedSkewProd.homeomorphProd ℝ E θ).symm
        (WeightedSkewProd.homeomorphProd ℝ E θ).symm.continuous := rfl

@[simp, norm_cast, grind =] lemma coe_univariateBanachWeightedGraphCompacts (θ : ℝ)
    [Fact (0 < θ)] :
    (univariateBanachWeightedGraphCompacts hp hα hV hjoin θ : Set (WeightedSkewProd ℝ E θ)) =
      WeightedSkewProd.ofProd '' univariateBanachFIFGraph hp hα hV hjoin := rfl

/-- Whenever a hyperbolic IFS $w$ on `Dynamics.WeightedSkewProd ℝ E θ` ($\theta > 0$) agrees
pointwise with `Dynamics.rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i)`, its attractor equals
`Dynamics.univariateBanachWeightedGraphCompacts`. -/
theorem univariateBanachWeightedGraphCompacts_eq_attractor {θ : ℝ} [Fact (0 < θ)]
    {w : Fin M → WeightedSkewProd ℝ E θ → WeightedSkewProd ℝ E θ}
    (hw_eq : ∀ i u, w i u = rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i) u)
    (hw : IsHyperbolicIFS w) :
    univariateBanachWeightedGraphCompacts hp hα hV hjoin θ = hw.attractor := by
  rw [univariateBanachWeightedGraphCompacts_def, univariateBanachGraphCompacts_eq_graphCompacts]
  exact (isRBCompatible_univariateBanachFIF hp hV hjoin).map_symm_graphCompacts_eq_attractor hα
    (WeightedSkewProd.homeomorphProd ℝ E θ) (fun i u ↦ by simp [hw_eq i u]) hw

/-- Projecting the attractor of any hyperbolic IFS on `Dynamics.WeightedSkewProd ℝ E θ` agreeing
with `Dynamics.rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i)` recovers
`Dynamics.univariateBanachFIFGraph`. -/
theorem toProd_image_attractor_eq_univariateBanachFIFGraph {θ : ℝ} [Fact (0 < θ)]
    {w : Fin M → WeightedSkewProd ℝ E θ → WeightedSkewProd ℝ E θ}
    (hw_eq : ∀ i u, w i u = rbWeightedSkewMap θ (fifSubMap p i) (α i) (V i) u)
    (hw : IsHyperbolicIFS w) :
    WeightedSkewProd.toProd '' (hw.attractor : Set (WeightedSkewProd ℝ E θ)) =
      univariateBanachFIFGraph hp hα hV hjoin :=
  univariateBanachFIFGraph_eq_fifGraph hp hα hV hjoin ▸
    (isRBCompatible_univariateBanachFIF hp hV hjoin).image_attractor_eq_fifGraph hα
      (WeightedSkewProd.homeomorphProd ℝ E θ) (fun i u ↦ by simp [hw_eq i u]) hw

end BanachUnivariateFIFExistenceAndGraph

section ShearedGraphMetricSpace

open Set
open scoped NNReal

/-- Type wrapper around `Set.Icc a b × E` equipped with the sheared graph metric `d_*` relative to
a reference function `h : Set.Icc a b → E`. -/
@[ext]
structure ShearedGraphSpace {E : Type*} (a b : ℝ) (h : Set.Icc a b → E) where
  /-- Construct a point of `Dynamics.ShearedGraphSpace a b h` from a pair in `Set.Icc a b × E`. -/
  ofProd ::
  /-- The underlying pair in `Set.Icc a b × E`. -/
  toProd : Set.Icc a b × E

/-- Sheared graph distance
$d_*((t_1, z_1), (t_2, z_2)) := |t_1 - t_2| + \|(z_1 - h(t_1)) - (z_2 - h(t_2))\|$ on
`Dynamics.ShearedGraphSpace a b h`. -/
def shearedDist {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {h : Set.Icc a b → E}
    (q₁ q₂ : ShearedGraphSpace a b h) : ℝ :=
  dist q₁.toProd.1 q₂.toProd.1 +
    dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1)

lemma shearedDist_def {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {h : Set.Icc a b → E} :
    shearedDist (E := E) (a := a) (b := b) (h := h) =
      fun q₁ q₂ ↦ dist q₁.toProd.1 q₂.toProd.1 +
        dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1) := rfl

@[simp, grind =] lemma shearedDist_apply {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {h : Set.Icc a b → E} (q₁ q₂ : ShearedGraphSpace a b h) :
    shearedDist q₁ q₂ = dist q₁.toProd.1 q₂.toProd.1 +
      dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1) := rfl

/-- Reflexivity of `Dynamics.shearedDist`. -/
lemma shearedDist_self {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {h : Set.Icc a b → E}
    (q : ShearedGraphSpace a b h) : shearedDist q q = 0 := by
  simp only [shearedDist_apply, dist_self, add_zero]

/-- Symmetry of `Dynamics.shearedDist`. -/
lemma shearedDist_comm {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {h : Set.Icc a b → E}
    (q₁ q₂ : ShearedGraphSpace a b h) : shearedDist q₁ q₂ = shearedDist q₂ q₁ := by
  simp only [shearedDist_apply, dist_comm]

/-- Nonnegativity of `Dynamics.shearedDist`. -/
lemma shearedDist_nonneg {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {h : Set.Icc a b → E}
    (q₁ q₂ : ShearedGraphSpace a b h) : 0 ≤ shearedDist q₁ q₂ :=
  add_nonneg dist_nonneg dist_nonneg

/-- Triangle inequality for `Dynamics.shearedDist`. -/
lemma shearedDist_triangle {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {h : Set.Icc a b → E}
    (q₁ q₂ q₃ : ShearedGraphSpace a b h) :
    shearedDist q₁ q₃ ≤ shearedDist q₁ q₂ + shearedDist q₂ q₃ := by
  have h1 := dist_triangle q₁.toProd.1 q₂.toProd.1 q₃.toProd.1
  have h2 := dist_triangle (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1)
    (q₃.toProd.2 - h q₃.toProd.1)
  simp only [shearedDist_apply]; linarith

/-- Separation of `Dynamics.shearedDist`: `shearedDist q₁ q₂ = 0` if and only if `q₁ = q₂`. -/
lemma shearedDist_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {h : Set.Icc a b → E}
    {q₁ q₂ : ShearedGraphSpace a b h} : shearedDist q₁ q₂ = 0 ↔ q₁ = q₂ := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ shearedDist_self q₁⟩
  rw [shearedDist_apply] at h0
  have h1 : dist q₁.toProd.1 q₂.toProd.1 = 0 := by
    linarith [dist_nonneg (x := q₁.toProd.2 - h q₁.toProd.1) (y := q₂.toProd.2 - h q₂.toProd.1),
      dist_nonneg (x := q₁.toProd.1) (y := q₂.toProd.1)]
  have h2 : dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1) = 0 := by
    linarith [dist_nonneg (x := q₁.toProd.1) (y := q₂.toProd.1)]
  have ht : q₁.toProd.1 = q₂.toProd.1 := dist_eq_zero.mp h1
  have hz_sub : q₁.toProd.2 - h q₁.toProd.1 = q₂.toProd.2 - h q₂.toProd.1 := dist_eq_zero.mp h2
  rw [ht] at hz_sub
  exact ShearedGraphSpace.ext (Prod.ext ht (sub_left_inj.mp hz_sub))

namespace ShearedGraphSpace

variable {E : Type*} {a b : ℝ} {h : Set.Icc a b → E}

instance instNonempty [Nonempty (Set.Icc a b)] [Nonempty E] :
    Nonempty (ShearedGraphSpace a b h) :=
  let ⟨t₀⟩ := ‹Nonempty (Set.Icc a b)›
  let ⟨z₀⟩ := ‹Nonempty E›
  ⟨ofProd (t₀, z₀)⟩

instance instInhabited [Inhabited (Set.Icc a b)] [Inhabited E] :
    Inhabited (ShearedGraphSpace a b h) := ⟨ofProd default⟩

@[simp] lemma toProd_ofProd (u : Set.Icc a b × E) :
    (ofProd u : ShearedGraphSpace a b h).toProd = u := rfl

@[simp, grind =] lemma ofProd_toProd (q : ShearedGraphSpace a b h) : ofProd q.toProd = q := rfl

lemma toProd_injective : Function.Injective (toProd (E := E) (a := a) (b := b) (h := h)) :=
  fun _ _ ↦ ShearedGraphSpace.ext

lemma ofProd_injective : Function.Injective (ofProd (E := E) (a := a) (b := b) (h := h)) :=
  fun _ _ heq ↦ congrArg toProd heq

instance instNontrivial [Nontrivial (Set.Icc a b × E)] : Nontrivial (ShearedGraphSpace a b h) :=
  ofProd_injective.nontrivial

@[simp, grind =] lemma toProd_inj {q₁ q₂ : ShearedGraphSpace a b h} :
    q₁.toProd = q₂.toProd ↔ q₁ = q₂ := toProd_injective.eq_iff

@[grind =] lemma ofProd_inj {u₁ u₂ : Set.Icc a b × E} :
    (ofProd u₁ : ShearedGraphSpace a b h) = ofProd u₂ ↔ u₁ = u₂ := ofProd_injective.eq_iff

variable (a b h) in
/-- Underlying-pair equivalence between `Dynamics.ShearedGraphSpace a b h` and
`Set.Icc a b × E`. -/
@[simps] def equivProd : ShearedGraphSpace a b h ≃ Set.Icc a b × E where
  toFun := toProd
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl

variable (a b h) in
lemma equivProd_def : equivProd a b h = ⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Metric space structure on `Dynamics.ShearedGraphSpace a b h` induced by
`Dynamics.shearedDist`. -/
noncomputable instance instMetricSpace [NormedAddCommGroup E] :
    MetricSpace (ShearedGraphSpace a b h) where
  dist := shearedDist
  dist_self := shearedDist_self
  dist_comm := shearedDist_comm
  dist_triangle := shearedDist_triangle
  eq_of_dist_eq_zero h0 := shearedDist_eq_zero_iff.mp h0

/-- Distance formula on `Dynamics.ShearedGraphSpace a b h` in terms of `Dynamics.shearedDist`. -/
lemma dist_eq [NormedAddCommGroup E] (q₁ q₂ : ShearedGraphSpace a b h) :
    dist q₁ q₂ = shearedDist q₁ q₂ := rfl

@[simp, grind =] lemma dist_ofProd [NormedAddCommGroup E] (u₁ u₂ : Set.Icc a b × E) :
    dist (ofProd u₁ : ShearedGraphSpace a b h) (ofProd u₂) =
      dist u₁.1 u₂.1 + dist (u₁.2 - h u₁.1) (u₂.2 - h u₂.1) := rfl

variable (a b h) in
/-- Shearing equivalence `Dynamics.ShearedGraphSpace a b h ≃ Set.Icc a b × E` sending
$(t, z) \mapsto (t, z - h(t))$. -/
@[simps] def shearEquiv [AddCommGroup E] : ShearedGraphSpace a b h ≃ Set.Icc a b × E where
  toFun q := (q.toProd.1, q.toProd.2 - h q.toProd.1)
  invFun u := ofProd (u.1, u.2 + h u.1)
  left_inv q := by ext <;> simp
  right_inv u := by ext <;> simp

variable (a b h) in
lemma shearEquiv_def [AddCommGroup E] :
    shearEquiv a b h =
      ⟨fun q ↦ (q.toProd.1, q.toProd.2 - h q.toProd.1), fun u ↦ ofProd (u.1, u.2 + h u.1),
        fun q ↦ by ext <;> simp, fun u ↦ by ext <;> simp⟩ := rfl

/-- `Dynamics.ShearedGraphSpace.shearEquiv a b h` is $1$-Lipschitz from the sheared metric
`d_*` onto the supremum product metric on `Set.Icc a b × E`. -/
lemma lipschitzWith_shearEquiv [NormedAddCommGroup E] : LipschitzWith 1 (shearEquiv a b h) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff, dist_eq, shearedDist_apply]
  exact ⟨le_add_of_nonneg_right dist_nonneg, le_add_of_nonneg_left dist_nonneg⟩

/-- `Dynamics.ShearedGraphSpace.shearEquiv a b h` is $2$-antilipschitz onto `Set.Icc a b × E`. -/
lemma antilipschitzWith_shearEquiv [NormedAddCommGroup E] :
    AntilipschitzWith 2 (shearEquiv a b h) := by
  refine AntilipschitzWith.of_le_mul_dist fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq, shearedDist_apply, Prod.dist_eq]
  have h1 : dist q₁.toProd.1 q₂.toProd.1 ≤
      max (dist (shearEquiv a b h q₁).1 (shearEquiv a b h q₂).1)
        (dist (shearEquiv a b h q₁).2 (shearEquiv a b h q₂).2) := le_max_left _ _
  have h2 : dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1) ≤
      max (dist (shearEquiv a b h q₁).1 (shearEquiv a b h q₂).1)
        (dist (shearEquiv a b h q₁).2 (shearEquiv a b h q₂).2) := le_max_right _ _
  linarith

/-- `Dynamics.ShearedGraphSpace.shearEquiv a b h` is $(2, 1)$-bi-Lipschitz. -/
theorem biLipschitzWith_shearEquiv [NormedAddCommGroup E] :
    BiLipschitzWith 2 1 (shearEquiv a b h) :=
  ⟨antilipschitzWith_shearEquiv, lipschitzWith_shearEquiv⟩

/-- The inverse `(Dynamics.ShearedGraphSpace.shearEquiv a b h).symm` is $(1, 2)$-bi-Lipschitz. -/
theorem biLipschitzWith_shearEquiv_symm [NormedAddCommGroup E] :
    BiLipschitzWith 1 2 (shearEquiv a b h).symm :=
  (shearEquiv a b h).biLipschitzWith_symm biLipschitzWith_shearEquiv

variable (a b h) in
/-- Shearing homeomorphism `Dynamics.ShearedGraphSpace a b h ≃ₜ Set.Icc a b × E` sending
$(t, z) \mapsto (t, z - h(t))$. -/
noncomputable def shearHomeomorph [NormedAddCommGroup E] :
    ShearedGraphSpace a b h ≃ₜ Set.Icc a b × E where
  toEquiv := shearEquiv a b h
  continuous_toFun := lipschitzWith_shearEquiv.continuous
  continuous_invFun := biLipschitzWith_shearEquiv_symm.lipschitzWith.continuous

variable (a b h) in
lemma shearHomeomorph_def [NormedAddCommGroup E] :
    shearHomeomorph a b h =
      ⟨shearEquiv a b h, lipschitzWith_shearEquiv.continuous,
        biLipschitzWith_shearEquiv_symm.lipschitzWith.continuous⟩ := rfl

@[simp, grind =] lemma shearHomeomorph_apply [NormedAddCommGroup E] (q : ShearedGraphSpace a b h) :
    shearHomeomorph a b h q = (q.toProd.1, q.toProd.2 - h q.toProd.1) := rfl

@[simp, grind =] lemma shearHomeomorph_symm_apply [NormedAddCommGroup E] (u : Set.Icc a b × E) :
    (shearHomeomorph a b h).symm u = ofProd (u.1, u.2 + h u.1) := rfl

@[simp] lemma shearHomeomorph_toEquiv [NormedAddCommGroup E] :
    (shearHomeomorph a b h).toEquiv = shearEquiv a b h := rfl

/-- Completeness of `Dynamics.ShearedGraphSpace a b h` whenever $E$ is complete. -/
instance instCompleteSpace [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (ShearedGraphSpace a b h) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have : CompleteSpace (Set.Icc a b) := isClosed_Icc.completeSpace_coe
  have hu_sh : CauchySeq (shearEquiv a b h ∘ u) :=
    lipschitzWith_shearEquiv.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu_sh
  refine ⟨(shearEquiv a b h).symm x, ?_⟩
  have hlim := ((biLipschitzWith_shearEquiv_symm (a := a) (b := b)
    (h := h)).lipschitzWith.continuous.tendsto x).comp hx
  exact hlim.congr fun n ↦ (shearEquiv a b h).symm_apply_apply (u n)

/-- When $h : [a, b] \to E$ is continuous, any Cauchy sequence in `Dynamics.ShearedGraphSpace a b h`
projects via `toProd` to a Cauchy sequence in `[a, b] × E` (by compactness of `[a, b]` and uniform
continuity of $h$). -/
theorem cauchySeq_toProd_of_continuous [NormedAddCommGroup E] (hh : Continuous h)
    {u : ℕ → ShearedGraphSpace a b h} (hu : CauchySeq u) :
    CauchySeq (toProd ∘ u) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hunif : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hh
  have hu_sh : CauchySeq (fun n ↦ shearEquiv a b h (u n)) :=
    lipschitzWith_shearEquiv.uniformContinuous.comp_cauchySeq hu
  have h1 : CauchySeq (fun n ↦ (u n).toProd.1) := by
    have h1_sh := (uniformContinuous_fst (α := Set.Icc a b) (β := E)).comp_cauchySeq hu_sh
    exact h1_sh
  have h2 : CauchySeq (fun n ↦ (u n).toProd.2 - h (u n).toProd.1) := by
    have h2_sh := (uniformContinuous_snd (α := Set.Icc a b) (β := E)).comp_cauchySeq hu_sh
    exact h2_sh
  have hh1 : CauchySeq (fun n ↦ h (u n).toProd.1) := hunif.comp_cauchySeq h1
  have hadd := h2.add hh1
  change CauchySeq (fun n ↦ (u n).toProd.2 - h (u n).toProd.1 + h (u n).toProd.1) at hadd
  have hsnd : CauchySeq (fun n ↦ (u n).toProd.2) := by
    simpa only [sub_add_cancel] using hadd
  exact h1.prodMk hsnd

/-- When $h : [a, b] \to E$ is continuous, `toProd` defines a homeomorphism
`Dynamics.ShearedGraphSpace a b h ≃ₜ Set.Icc a b × E`. -/
noncomputable def toProdHomeomorph [NormedAddCommGroup E] (hh : Continuous h) :
    ShearedGraphSpace a b h ≃ₜ Set.Icc a b × E where
  toEquiv := equivProd a b h
  continuous_toFun := by
    change Continuous (toProd (E := E) (a := a) (b := b) (h := h))
    have heq : (toProd (E := E) (a := a) (b := b) (h := h)) =
        fun q ↦ ((shearHomeomorph a b h q).1,
          (shearHomeomorph a b h q).2 + h (shearHomeomorph a b h q).1) := by
      ext q <;> simp
    rw [heq]
    have hc := (shearHomeomorph a b h).continuous
    exact (continuous_fst.comp hc).prodMk
      ((continuous_snd.comp hc).add (hh.comp (continuous_fst.comp hc)))
  continuous_invFun := by
    change Continuous (ofProd (E := E) (a := a) (b := b) (h := h))
    have heq : (ofProd (E := E) (a := a) (b := b) (h := h)) =
        fun u ↦ (shearHomeomorph a b h).symm (u.1, u.2 - h u.1) := by
      ext u <;> simp
    rw [heq]
    exact (shearHomeomorph a b h).symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.sub (hh.comp continuous_fst)))

lemma toProdHomeomorph_def [NormedAddCommGroup E] (hh : Continuous h) :
    toProdHomeomorph hh =
      ⟨equivProd a b h, (toProdHomeomorph hh).continuous_toFun,
        (toProdHomeomorph hh).continuous_invFun⟩ := rfl

@[simp, grind =] lemma toProdHomeomorph_apply [NormedAddCommGroup E] (hh : Continuous h)
    (q : ShearedGraphSpace a b h) : toProdHomeomorph hh q = q.toProd := rfl

@[simp, grind =] lemma toProdHomeomorph_symm_apply [NormedAddCommGroup E] (hh : Continuous h)
    (u : Set.Icc a b × E) : (toProdHomeomorph hh).symm u = ofProd u := rfl

@[simp] lemma toProdHomeomorph_toEquiv [NormedAddCommGroup E] (hh : Continuous h) :
    (toProdHomeomorph hh).toEquiv = equivProd a b h := rfl

/-- Sharpness witness for `Dynamics.ShearedGraphSpace.toProdHomeomorph`: when $h$ has a jump
discontinuity at $0$ on $[0, 1]$, `toProd` is not continuous. -/
theorem not_continuous_toProd_of_jump :
    let hJump : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ if t.val = 0 then 1 else 0
    ¬ Continuous (toProd (E := ℝ) (a := 0) (b := 1) (h := hJump)) := by
  intro hJump hc
  have hmem : ∀ n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  let qn : ℕ → ShearedGraphSpace (0 : ℝ) 1 hJump :=
    fun n ↦ ofProd (⟨1 / (n + 1 : ℝ), hmem n⟩, 0)
  let q0 : ShearedGraphSpace (0 : ℝ) 1 hJump := ofProd (⟨0, ⟨le_rfl, zero_le_one⟩⟩, 1)
  have htend : Filter.Tendsto qn Filter.atTop (nhds q0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos : (1 : ℝ) / (n + 1 : ℝ) ≠ 0 := one_div_ne_zero hn_pos.ne'
    have hdist_q : dist (qn n) q0 = 1 / (n + 1 : ℝ) := by
      change dist (⟨1 / (n + 1 : ℝ), hmem n⟩ : Set.Icc (0 : ℝ) 1) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ +
        dist ((0 : ℝ) - hJump ⟨1 / (n + 1 : ℝ), hmem n⟩)
          ((1 : ℝ) - hJump ⟨0, ⟨le_rfl, zero_le_one⟩⟩) = 1 / (n + 1 : ℝ)
      have hj1 : hJump ⟨1 / (n + 1 : ℝ), hmem n⟩ = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hpos
      have hj0 : hJump ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have h1 : dist (⟨1 / (n + 1 : ℝ), hmem n⟩ : Set.Icc (0 : ℝ) 1)
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 / (n + 1 : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hn_pos)]
      have h2 : dist ((0 : ℝ) - hJump ⟨1 / (n + 1 : ℝ), hmem n⟩)
          ((1 : ℝ) - hJump ⟨0, ⟨le_rfl, zero_le_one⟩⟩) = 0 := by
        rw [hj1, hj0]; norm_num
      rw [h1, h2, add_zero]
    rw [hdist_q]
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans_lt hN
  have hsnd := (continuous_snd.tendsto q0.toProd).comp ((hc.tendsto q0).comp htend)
  change Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds (1 : ℝ)) at hsnd
  have h01 : (0 : ℝ) = 1 := tendsto_const_nhds_iff.mp hsnd
  norm_num at h01

/-- When $h : [a, b] \to E$ is $L$-Lipschitz, `toProd` is $(\max(1, L))$-Lipschitz from
`Dynamics.ShearedGraphSpace a b h` to `Set.Icc a b × E`. -/
theorem lipschitzWith_toProd [NormedAddCommGroup E] {L : ℝ≥0} (hL : LipschitzWith L h) :
    LipschitzWith (max 1 L) (toProd (E := E) (a := a) (b := b) (h := h)) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Prod.dist_eq, max_le_iff, dist_eq, shearedDist_apply, NNReal.coe_max, NNReal.coe_one]
  set t₁ := q₁.toProd.1; set t₂ := q₂.toProd.1
  set z₁ := q₁.toProd.2; set z₂ := q₂.toProd.2
  have hM1 : (1 : ℝ) ≤ max 1 (L : ℝ) := le_max_left _ _
  have hML : (L : ℝ) ≤ max 1 (L : ℝ) := le_max_right _ _
  have hd_nonneg : 0 ≤ dist t₁ t₂ + dist (z₁ - h t₁) (z₂ - h t₂) :=
    add_nonneg dist_nonneg dist_nonneg
  refine ⟨?_, ?_⟩
  · calc dist t₁ t₂
        ≤ 1 * (dist t₁ t₂ + dist (z₁ - h t₁) (z₂ - h t₂)) := by
          linarith [dist_nonneg (x := z₁ - h t₁) (y := z₂ - h t₂)]
      _ ≤ max 1 (L : ℝ) * (dist t₁ t₂ + dist (z₁ - h t₁) (z₂ - h t₂)) :=
          mul_le_mul_of_nonneg_right hM1 hd_nonneg
  · have htri : dist z₁ z₂ ≤ dist (z₁ - h t₁) (z₂ - h t₂) + dist (h t₁) (h t₂) := by
      have heq : dist z₁ z₂ = dist ((z₁ - h t₁) + h t₁) ((z₂ - h t₂) + h t₂) := by
        simp only [sub_add_cancel]
      rw [heq]
      refine (dist_triangle _ ((z₂ - h t₂) + h t₁) _).trans ?_
      rw [dist_add_right, dist_add_left]
    have hLip := hL.dist_le_mul t₁ t₂
    calc dist z₁ z₂
        ≤ dist (z₁ - h t₁) (z₂ - h t₂) + (L : ℝ) * dist t₁ t₂ := by linarith
      _ ≤ max 1 (L : ℝ) * dist (z₁ - h t₁) (z₂ - h t₂) + max 1 (L : ℝ) * dist t₁ t₂ :=
          add_le_add (le_mul_of_one_le_left dist_nonneg hM1)
            (mul_le_mul_of_nonneg_right hML dist_nonneg)
      _ = max 1 (L : ℝ) * (dist t₁ t₂ + dist (z₁ - h t₁) (z₂ - h t₂)) := by ring

/-- When $h : [a, b] \to E$ is $L$-Lipschitz, `toProd` is $(2 + L)$-antilipschitz from
`Dynamics.ShearedGraphSpace a b h` to `Set.Icc a b × E`. -/
theorem antilipschitzWith_toProd [NormedAddCommGroup E] {L : ℝ≥0} (hL : LipschitzWith L h) :
    AntilipschitzWith (2 + L) (toProd (E := E) (a := a) (b := b) (h := h)) := by
  refine AntilipschitzWith.of_le_mul_dist fun q₁ q₂ ↦ ?_
  rw [dist_eq, shearedDist_apply, Prod.dist_eq, NNReal.coe_add, NNReal.coe_ofNat]
  set t₁ := q₁.toProd.1; set t₂ := q₂.toProd.1
  set z₁ := q₁.toProd.2; set z₂ := q₂.toProd.2
  have htri : dist (z₁ - h t₁) (z₂ - h t₂) ≤ dist z₁ z₂ + dist (h t₁) (h t₂) := by
    refine (dist_triangle (z₁ - h t₁) (z₂ - h t₁) (z₂ - h t₂)).trans ?_
    rw [dist_sub_right, dist_sub_left]
  have hLip := hL.dist_le_mul t₁ t₂
  have hm1 : dist t₁ t₂ ≤ max (dist t₁ t₂) (dist z₁ z₂) := le_max_left _ _
  have hm2 : dist z₁ z₂ ≤ max (dist t₁ t₂) (dist z₁ z₂) := le_max_right _ _
  calc dist t₁ t₂ + dist (z₁ - h t₁) (z₂ - h t₂)
      ≤ (1 + (L : ℝ)) * dist t₁ t₂ + dist z₁ z₂ := by linarith
    _ ≤ (1 + (L : ℝ)) * max (dist t₁ t₂) (dist z₁ z₂) + max (dist t₁ t₂) (dist z₁ z₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 (by positivity)) hm2
    _ = (2 + (L : ℝ)) * max (dist t₁ t₂) (dist z₁ z₂) := by ring

/-- When $h : [a, b] \to E$ is $L$-Lipschitz, `toProd` is $(2 + L, \max(1, L))$-bi-Lipschitz
between `Dynamics.ShearedGraphSpace a b h` and `Set.Icc a b × E`. -/
theorem biLipschitzWith_toProd [NormedAddCommGroup E] {L : ℝ≥0} (hL : LipschitzWith L h) :
    BiLipschitzWith (2 + L) (max 1 L) (toProd (E := E) (a := a) (b := b) (h := h)) :=
  ⟨antilipschitzWith_toProd hL, lipschitzWith_toProd hL⟩

/-- When $h : [a, b] \to E$ is $L$-Lipschitz, `ofProd` is $(\max(1, L), 2 + L)$-bi-Lipschitz
between `Set.Icc a b × E` and `Dynamics.ShearedGraphSpace a b h`. -/
theorem biLipschitzWith_ofProd [NormedAddCommGroup E] {L : ℝ≥0} (hL : LipschitzWith L h) :
    BiLipschitzWith (max 1 L) (2 + L) (ofProd (E := E) (a := a) (b := b) (h := h)) :=
  (equivProd a b h).biLipschitzWith_symm (biLipschitzWith_toProd hL)

end ShearedGraphSpace

end ShearedGraphMetricSpace

section ShearedFIFContraction

open Set TopologicalSpace
open scoped NNReal

/-- For strictly increasing nodes $p_0 < \dots < p_M$ with $M \ge 2$, every affine scaling
coefficient satisfies `Dynamics.fifScaleCoeff p i < 1`. -/
theorem fifScaleCoeff_lt_one_of_two_le {M : ℕ} (hM : 2 ≤ M) {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (i : Fin M) : fifScaleCoeff p i < 1 := by
  have hden : 0 < p (Fin.last M) - p 0 :=
    sub_pos.mpr (hp (Fin.lt_def.mpr (by simp; omega)))
  rw [fifScaleCoeff_apply, div_lt_one hden]
  by_cases hi0 : i.val = 0
  · have h0 : p i.castSucc = p 0 := congrArg p (Fin.ext hi0)
    have hlt : i.succ < Fin.last M := Fin.lt_def.mpr (by simp [Fin.val_succ, hi0]; omega)
    linarith [hp hlt]
  · have h0 : (0 : Fin (M + 1)) < i.castSucc := Fin.lt_def.mpr (Nat.pos_of_ne_zero hi0)
    have hle : p i.succ ≤ p (Fin.last M) := hp.monotone (Fin.le_last _)
    linarith [hp h0]

/-- Affine subinterval maps `Dynamics.fifSubMap p i` preserve $[p_0, p_M]$ under
`StrictMono p`. -/
lemma fifSubMap_mem_domain {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M)
    {t : ℝ} (ht : t ∈ Icc (p 0) (p (Fin.last M))) :
    fifSubMap p i t ∈ Icc (p 0) (p (Fin.last M)) :=
  fifSubMap_mem_domain_aux hp i ht

/-- Distance scaling along `Dynamics.fifSubMap p i`:
`dist (fifSubMap p i t₁) (fifSubMap p i t₂) = fifScaleCoeff p i * dist t₁ t₂`. -/
lemma dist_fifSubMap {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (i : Fin M) (t₁ t₂ : ℝ) :
    dist (fifSubMap p i t₁) (fifSubMap p i t₂) = fifScaleCoeff p i * dist t₁ t₂ := by
  rw [Real.dist_eq, Real.dist_eq, fifSubMap_apply, fifSubMap_apply]
  have hsub : fifScaleCoeff p i * t₁ + fifShiftCoeff p i -
      (fifScaleCoeff p i * t₂ + fifShiftCoeff p i) = fifScaleCoeff p i * (t₁ - t₂) := by ring
  rw [hsub, abs_mul, abs_of_pos (fifScaleCoeff_pos hp i)]

/-- The $i$-th sheared FIF branch map $(t, z) \mapsto (S_i(t), \alpha_i \cdot z + V_i(t))$ on
`Dynamics.ShearedGraphSpace (p 0) (p (Fin.last M)) h`. -/
noncomputable def shearedFIFBranch {M : ℕ} {E : Type*} [Add E] [SMul ℝ E]
    {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (α : Fin M → ℝ) (V : Fin M → ℝ → E)
    (h : Icc (p 0) (p (Fin.last M)) → E) (i : Fin M)
    (q : ShearedGraphSpace (p 0) (p (Fin.last M)) h) :
    ShearedGraphSpace (p 0) (p (Fin.last M)) h :=
  ⟨(⟨fifSubMap p i q.toProd.1.val, fifSubMap_mem_domain hp i q.toProd.1.property⟩,
    α i • q.toProd.2 + V i q.toProd.1.val)⟩

lemma shearedFIFBranch_def {M : ℕ} {E : Type*} [Add E] [SMul ℝ E]
    {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (α : Fin M → ℝ) (V : Fin M → ℝ → E)
    (h : Icc (p 0) (p (Fin.last M)) → E) (i : Fin M) :
    shearedFIFBranch hp α V h i =
      fun q ↦ ⟨(⟨fifSubMap p i q.toProd.1.val, fifSubMap_mem_domain hp i q.toProd.1.property⟩,
        α i • q.toProd.2 + V i q.toProd.1.val)⟩ := rfl

@[simp, grind =] lemma shearedFIFBranch_apply {M : ℕ} {E : Type*} [Add E] [SMul ℝ E]
    {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (α : Fin M → ℝ) (V : Fin M → ℝ → E)
    (h : Icc (p 0) (p (Fin.last M)) → E) (i : Fin M)
    (q : ShearedGraphSpace (p 0) (p (Fin.last M)) h) :
    shearedFIFBranch hp α V h i q =
      ⟨(⟨fifSubMap p i q.toProd.1.val, fifSubMap_mem_domain hp i q.toProd.1.property⟩,
        α i • q.toProd.2 + V i q.toProd.1.val)⟩ := rfl

/-- Lipschitz bound on `Dynamics.ShearedGraphSpace (p 0) (p (Fin.last M)) h`: whenever $h$
satisfies $h(S_i(t)) = \alpha_i \cdot h(t) + V_i(t)$ on $[p_0, p_M]$, `Dynamics.shearedFIFBranch`
is Lipschitz with constant `max (fifScaleCoeff p i) |α i|` without any regularity assumption on
$V_i$. -/
theorem lipschitzWith_shearedFIFBranch {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : Fin (M + 1) → ℝ} (hp : StrictMono p) {α : Fin M → ℝ}
    {V : Fin M → ℝ → E} {h : Icc (p 0) (p (Fin.last M)) → E} {i : Fin M}
    (hfunc : ∀ t : Icc (p 0) (p (Fin.last M)),
      h ⟨fifSubMap p i t.val, fifSubMap_mem_domain hp i t.property⟩ = α i • h t + V i t.val) :
    LipschitzWith (Real.toNNReal (max (fifScaleCoeff p i) |α i|))
      (shearedFIFBranch hp α V h i) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  have hc_nonneg : 0 ≤ max (fifScaleCoeff p i) |α i| :=
    le_trans (abs_nonneg _) (le_max_right _ _)
  rw [Real.coe_toNNReal _ hc_nonneg, ShearedGraphSpace.dist_eq, ShearedGraphSpace.dist_eq,
    shearedDist_apply, shearedDist_apply]
  have h1 : dist (shearedFIFBranch hp α V h i q₁).toProd.1
      (shearedFIFBranch hp α V h i q₂).toProd.1 =
      fifScaleCoeff p i * dist q₁.toProd.1 q₂.toProd.1 := by
    simpa only [shearedFIFBranch_apply, Subtype.dist_eq] using
      dist_fifSubMap hp i q₁.toProd.1.val q₂.toProd.1.val
  have hsub (q : ShearedGraphSpace (p 0) (p (Fin.last M)) h) :
      (shearedFIFBranch hp α V h i q).toProd.2 -
        h (shearedFIFBranch hp α V h i q).toProd.1 =
        α i • (q.toProd.2 - h q.toProd.1) := by
    simp only [shearedFIFBranch_apply]
    rw [hfunc q.toProd.1, smul_sub]
    abel
  have h2 : dist ((shearedFIFBranch hp α V h i q₁).toProd.2 -
      h (shearedFIFBranch hp α V h i q₁).toProd.1)
      ((shearedFIFBranch hp α V h i q₂).toProd.2 -
        h (shearedFIFBranch hp α V h i q₂).toProd.1) =
      |α i| * dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1) := by
    rw [hsub q₁, hsub q₂, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [h1, h2]
  have hm1 : fifScaleCoeff p i ≤ max (fifScaleCoeff p i) |α i| := le_max_left _ _
  have hm2 : |α i| ≤ max (fifScaleCoeff p i) |α i| := le_max_right _ _
  calc fifScaleCoeff p i * dist q₁.toProd.1 q₂.toProd.1 +
        |α i| * dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1)
      ≤ max (fifScaleCoeff p i) |α i| * dist q₁.toProd.1 q₂.toProd.1 +
          max (fifScaleCoeff p i) |α i| *
            dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1) :=
        add_le_add (mul_le_mul_of_nonneg_right hm1 dist_nonneg)
          (mul_le_mul_of_nonneg_right hm2 dist_nonneg)
    _ = max (fifScaleCoeff p i) |α i| *
          (dist q₁.toProd.1 q₂.toProd.1 +
            dist (q₁.toProd.2 - h q₁.toProd.1) (q₂.toProd.2 - h q₂.toProd.1)) := by ring

/-- Strict contraction of `Dynamics.shearedFIFBranch` on `Dynamics.ShearedGraphSpace` when
`fifScaleCoeff p i < 1` and `|α i| < 1`. -/
theorem contractingWith_shearedFIFBranch {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : Fin (M + 1) → ℝ} (hp : StrictMono p) {α : Fin M → ℝ}
    {V : Fin M → ℝ → E} {h : Icc (p 0) (p (Fin.last M)) → E} {i : Fin M}
    (hscale : fifScaleCoeff p i < 1) (hα : |α i| < 1)
    (hfunc : ∀ t : Icc (p 0) (p (Fin.last M)),
      h ⟨fifSubMap p i t.val, fifSubMap_mem_domain hp i t.property⟩ = α i • h t + V i t.val) :
    ContractingWith (Real.toNNReal (max (fifScaleCoeff p i) |α i|))
      (shearedFIFBranch hp α V h i) :=
  ⟨Real.toNNReal_lt_one.mpr (max_lt hscale hα), lipschitzWith_shearedFIFBranch hp hfunc⟩

/-- Strict contraction of `Dynamics.shearedFIFBranch` for $M \ge 2$ and $|\alpha_i| < 1$. -/
theorem contractingWith_shearedFIFBranch_of_two_le {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hM : 2 ≤ M) {p : Fin (M + 1) → ℝ} (hp : StrictMono p) {α : Fin M → ℝ}
    {V : Fin M → ℝ → E} {h : Icc (p 0) (p (Fin.last M)) → E} {i : Fin M} (hα : |α i| < 1)
    (hfunc : ∀ t : Icc (p 0) (p (Fin.last M)),
      h ⟨fifSubMap p i t.val, fifSubMap_mem_domain hp i t.property⟩ = α i • h t + V i t.val) :
    ContractingWith (Real.toNNReal (max (fifScaleCoeff p i) |α i|))
      (shearedFIFBranch hp α V h i) :=
  contractingWith_shearedFIFBranch hp (fifScaleCoeff_lt_one_of_two_le hM hp i) hα hfunc

/-- Hyperbolicity with explicit contraction factor for the sheared branch IFS when
`fifScaleCoeff p i < 1` and `IsRBVerticallyContractive α`. -/
theorem isHyperbolicIFSWith_shearedFIFBranch {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : Fin (M + 1) → ℝ} (hp : StrictMono p) {α : Fin M → ℝ}
    {V : Fin M → ℝ → E} {h : Icc (p 0) (p (Fin.last M)) → E}
    (hscale : ∀ i : Fin M, fifScaleCoeff p i < 1) (hα : IsRBVerticallyContractive α)
    (hfunc : ∀ i : Fin M, ∀ t : Icc (p 0) (p (Fin.last M)),
      h ⟨fifSubMap p i t.val, fifSubMap_mem_domain hp i t.property⟩ = α i • h t + V i t.val) :
    IsHyperbolicIFSWith
      (Finset.univ.sup fun i : Fin M ↦ Real.toNNReal (max (fifScaleCoeff p i) |α i|))
      (shearedFIFBranch hp α V h) := by
  rw [isHyperbolicIFSWith_iff]
  refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i _ ↦
      Real.toNNReal_lt_one.mpr (max_lt (hscale i) (hα.abs_lt_one i)), fun i ↦
    (lipschitzWith_shearedFIFBranch hp (hfunc i)).weaken
      (Finset.le_sup (f := fun j : Fin M ↦ Real.toNNReal (max (fifScaleCoeff p j) |α j|))
        (Finset.mem_univ i))⟩

/-- Hyperbolicity of the sheared branch IFS `Dynamics.shearedFIFBranch` for $M \ge 2$ and
vertically contractive $\alpha$. -/
theorem isHyperbolicIFS_shearedFIFBranch_of_two_le {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hM : 2 ≤ M) {p : Fin (M + 1) → ℝ} (hp : StrictMono p) {α : Fin M → ℝ}
    {V : Fin M → ℝ → E} {h : Icc (p 0) (p (Fin.last M)) → E}
    (hα : IsRBVerticallyContractive α)
    (hfunc : ∀ i : Fin M, ∀ t : Icc (p 0) (p (Fin.last M)),
      h ⟨fifSubMap p i t.val, fifSubMap_mem_domain hp i t.property⟩ = α i • h t + V i t.val) :
    IsHyperbolicIFS (shearedFIFBranch hp α V h) :=
  (isHyperbolicIFSWith_shearedFIFBranch hp (fun i ↦ fifScaleCoeff_lt_one_of_two_le hM hp i) hα
    hfunc).isHyperbolicIFS

/-- The sheared graph of `Dynamics.univariateBanachFIF` inside `Dynamics.ShearedGraphSpace` equals
the Hutchinson attractor of `Dynamics.shearedFIFBranch`, and projecting along `toProd` recovers
`Dynamics.univariateBanachFIFGraph`. -/
theorem shearedBanachFIFAttractor_eq {M : ℕ} [NeZero M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : Fin (M + 1) → ℝ} {q : Fin (M + 1) → E}
    {α : Fin M → ℝ} {V : Fin M → ℝ → E} (hp : StrictMono p)
    (hα : IsRBVerticallyContractive α)
    (hV : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M))))
    (hjoin : IsBanachFIFEndpointJoined p q α V)
    [Nonempty (Icc (p 0) (p (Fin.last M)))]
    (hw : IsHyperbolicIFS (shearedFIFBranch hp α V
      (fun t : Icc (p 0) (p (Fin.last M)) ↦ univariateBanachFIF hp hα hV hjoin t.val))) :
    (hw.attractor : Set (ShearedGraphSpace (p 0) (p (Fin.last M))
        (fun t : Icc (p 0) (p (Fin.last M)) ↦ univariateBanachFIF hp hα hV hjoin t.val))) =
      (fun t : Icc (p 0) (p (Fin.last M)) ↦
        ShearedGraphSpace.ofProd (t, univariateBanachFIF hp hα hV hjoin t.val)) '' univ ∧
      (fun r : ShearedGraphSpace (p 0) (p (Fin.last M))
          (fun t : Icc (p 0) (p (Fin.last M)) ↦ univariateBanachFIF hp hα hV hjoin t.val) ↦
          (r.toProd.1.val, r.toProd.2)) '' (hw.attractor : Set _) =
        univariateBanachFIFGraph hp hα hV hjoin := by
  let h : Icc (p 0) (p (Fin.last M)) → E := fun t ↦ univariateBanachFIF hp hα hV hjoin t.val
  have hh_cont : Continuous h :=
    (continuous_univariateBanachFIF hp hα hV hjoin).comp continuous_subtypeVal
  let G : Set (ShearedGraphSpace (p 0) (p (Fin.last M)) h) :=
    (fun t : Icc (p 0) (p (Fin.last M)) ↦ ShearedGraphSpace.ofProd (t, h t)) '' univ
  have hG_comp : IsCompact G := by
    have : CompactSpace (Icc (p 0) (p (Fin.last M))) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hmap : Continuous (fun t : Icc (p 0) (p (Fin.last M)) ↦
        ShearedGraphSpace.ofProd (h := h) (t, h t)) :=
      (ShearedGraphSpace.toProdHomeomorph hh_cont).symm.continuous.comp
        (continuous_id.prodMk hh_cont)
    exact isCompact_univ.image hmap
  let K : NonemptyCompacts (ShearedGraphSpace (p 0) (p (Fin.last M)) h) :=
    ⟨⟨G, hG_comp⟩, univ_nonempty.image _⟩
  have hinv : (⋃ i : Fin M, shearedFIFBranch hp α V h i '' G) = G := by
    ext r
    simp only [mem_iUnion, mem_image, mem_univ, true_and, G]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, _, ⟨t, rfl⟩, rfl⟩
      refine ⟨⟨fifSubMap p i t.val, fifSubMap_mem_domain hp i t.property⟩, ?_⟩
      apply ShearedGraphSpace.ext
      refine Prod.ext rfl ?_
      exact univariateBanachFIF_fifSubMap_eq hp hα hV hjoin i t.property
    · rintro ⟨t, rfl⟩
      have ht_u : t.val ∈ ⋃ i : Fin M, Icc (p i.castSucc) (p i.succ) :=
        (iUnion_Icc_eq_Icc hp.monotone).symm ▸ t.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht_u
      obtain ⟨s, hs, hst⟩ := (image_fifSubMap_Icc hp i).symm ▸ hi
      refine ⟨i, ShearedGraphSpace.ofProd (⟨s, hs⟩, h ⟨s, hs⟩), ⟨⟨s, hs⟩, rfl⟩, ?_⟩
      apply ShearedGraphSpace.ext
      refine Prod.ext (Subtype.ext hst) ?_
      change α i • univariateBanachFIF hp hα hV hjoin s + V i s =
        univariateBanachFIF hp hα hV hjoin t.val
      rw [← hst]
      exact (univariateBanachFIF_fifSubMap_eq hp hα hV hjoin i hs).symm
  have hattr : K = hw.attractor := eq_attractor_of_iUnion_image_eq hw hinv
  have hattr_set : (hw.attractor : Set (ShearedGraphSpace (p 0) (p (Fin.last M)) h)) = G := by
    change (hw.attractor : Set (ShearedGraphSpace (p 0) (p (Fin.last M)) h)) = (K : Set _)
    rw [hattr]
  refine ⟨hattr_set, ?_⟩
  rw [hattr_set]
  ext ⟨x, z⟩
  simp only [mem_image, mem_univ, true_and, G, univariateBanachFIFGraph_def, mem_Icc,
    Prod.mk.injEq, h]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl, rfl⟩
    exact ⟨t.val, t.property, rfl, rfl⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨ShearedGraphSpace.ofProd (⟨t, ht⟩, univariateBanachFIF hp hα hV hjoin t),
      ⟨⟨t, ht⟩, rfl⟩, rfl, rfl⟩

end ShearedFIFContraction

section BanachWitnesses

open Set
open scoped NNReal

/-- Partition nodes $p_k = k$ ($k \in \mathrm{Fin}\,3$) on $[0, 2]$ for the parabolic
`EuclideanSpace ℝ (Fin 2)` witness. -/
noncomputable def parabolicFIFNodes : Fin 3 → ℝ := fun k ↦ (k : ℝ)

lemma parabolicFIFNodes_def : parabolicFIFNodes = fun k : Fin 3 ↦ (k : ℝ) := rfl

@[simp, grind =] lemma parabolicFIFNodes_apply (k : Fin 3) :
    parabolicFIFNodes k = (k : ℝ) := rfl

/-- Interpolation ordinates $q_k = (k, k(2 - k)) \in \mathbb{R}^2$ ($k \in \mathrm{Fin}\,3$). -/
noncomputable def parabolicFIFOrd : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ WithLp.toLp 2 ![(k : ℝ), (k : ℝ) * (2 - (k : ℝ))]

lemma parabolicFIFOrd_def :
    parabolicFIFOrd = fun k : Fin 3 ↦ WithLp.toLp 2 ![(k : ℝ), (k : ℝ) * (2 - (k : ℝ))] := rfl

/-- Vertical contraction factors $\alpha_i = 1 / 4$ ($i \in \mathrm{Fin}\,2$). -/
noncomputable def parabolicFIFScale : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)

lemma parabolicFIFScale_def : parabolicFIFScale = fun _ : Fin 2 ↦ (1 / 4 : ℝ) := rfl

@[simp, grind =] lemma parabolicFIFScale_apply (i : Fin 2) :
    parabolicFIFScale i = (1 / 4 : ℝ) := rfl

/-- Affine vertical perturbations $V_i(t) = (t/4 + i,\, i + (1/2 - i)t)$ in $\mathbb{R}^2$. -/
noncomputable def parabolicFIFPerturb : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun i t ↦ WithLp.toLp 2 ![t / 4 + (i : ℝ), (i : ℝ) + (1 / 2 - (i : ℝ)) * t]

lemma parabolicFIFPerturb_def :
    parabolicFIFPerturb =
      fun (i : Fin 2) (t : ℝ) ↦ WithLp.toLp 2 ![t / 4 + (i : ℝ), (i : ℝ) + (1 / 2 - (i : ℝ)) * t] :=
  rfl

/-- Strict monotonicity of `Dynamics.parabolicFIFNodes`. -/
lemma strictMono_parabolicFIFNodes : StrictMono parabolicFIFNodes :=
  fun _ _ hij ↦ Nat.cast_lt.mpr hij

/-- Vertical contractivity of `Dynamics.parabolicFIFScale`. -/
lemma isRBVerticallyContractive_parabolicFIFScale :
    IsRBVerticallyContractive parabolicFIFScale := fun _ ↦ by
  change |(1 / 4 : ℝ)| < 1; norm_num

/-- Continuity of `Dynamics.parabolicFIFPerturb i` on $[0, 2]$. -/
lemma continuousOn_parabolicFIFPerturb (i : Fin 2) :
    ContinuousOn (parabolicFIFPerturb i)
      (Icc (parabolicFIFNodes 0) (parabolicFIFNodes (Fin.last 2))) := by
  refine Continuous.continuousOn ?_
  have hpi : Continuous (fun t : ℝ ↦
      (fun j : Fin 2 ↦ ![t / 4 + (i : ℝ), (i : ℝ) + (1 / 2 - (i : ℝ)) * t] j)) :=
    continuous_pi fun j ↦ by fin_cases j <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

/-- Positive two-subinterval Banach FIF witness in `EuclideanSpace ℝ (Fin 2)` ($M = 2$) on
$[0, 2]$ interpolating $(0, 0), (1, 1), (2, 0)$ with $\alpha_i = 1 / 4$ and non-constant affine
perturbations $V_0(t) = (t/4, t/2)$, $V_1(t) = (t/4 + 1, 1 - t/2)$. -/
theorem isBanachFIFEndpointJoined_twoSubinterval :
    IsBanachFIFEndpointJoined parabolicFIFNodes parabolicFIFOrd parabolicFIFScale
      parabolicFIFPerturb := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> ext j <;> fin_cases i <;> fin_cases j <;>
    simp [parabolicFIFNodes, parabolicFIFOrd, parabolicFIFScale, parabolicFIFPerturb,
      Fin.last] <;> ring

/-- Negative two-subinterval Banach FIF witness in `EuclideanSpace ℝ (Fin 2)` ($M = 2$) with
$\alpha_i = 2$. -/
theorem not_isBanachFIFEndpointJoined_twoSubinterval_expanding :
    ¬ IsBanachFIFEndpointJoined parabolicFIFNodes parabolicFIFOrd (fun _ : Fin 2 ↦ (2 : ℝ))
        parabolicFIFPerturb := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h.right_eq 0)
  simp [parabolicFIFNodes, parabolicFIFOrd, parabolicFIFPerturb, Fin.last] at h0
  norm_num at h0

/-- Joint non-vacuity witness on $[0, 2]$ ($M = 2$) in `EuclideanSpace ℝ (Fin 2)` satisfying
`StrictMono p`, `Dynamics.IsRBVerticallyContractive α`, continuity of $V_i$, and
`Dynamics.IsBanachFIFEndpointJoined`. -/
theorem exists_isBanachFIFEndpointJoined_and_contractive :
    ∃ (p : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → ℝ)
      (V : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      StrictMono p ∧ IsRBVerticallyContractive α ∧
        (∀ i : Fin 2, ContinuousOn (V i) (Icc (p 0) (p (Fin.last 2)))) ∧
        IsBanachFIFEndpointJoined p q α V :=
  ⟨parabolicFIFNodes, parabolicFIFOrd, parabolicFIFScale, parabolicFIFPerturb,
    strictMono_parabolicFIFNodes, isRBVerticallyContractive_parabolicFIFScale,
    continuousOn_parabolicFIFPerturb, isBanachFIFEndpointJoined_twoSubinterval⟩

/-- Negative witness on $[0, 2]$ ($M = 2$) in `EuclideanSpace ℝ (Fin 2)` failing both
`Dynamics.IsRBVerticallyContractive` and `Dynamics.IsBanachFIFEndpointJoined`. -/
theorem exists_not_isBanachFIFEndpointJoined_and_not_contractive :
    ∃ (p : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → ℝ)
      (V : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      StrictMono p ∧ (∀ i : Fin 2, ContinuousOn (V i) (Icc (p 0) (p (Fin.last 2)))) ∧
        ¬ IsRBVerticallyContractive α ∧ ¬ IsBanachFIFEndpointJoined p q α V :=
  ⟨parabolicFIFNodes, parabolicFIFOrd, (fun _ : Fin 2 ↦ (2 : ℝ)), parabolicFIFPerturb,
    strictMono_parabolicFIFNodes, continuousOn_parabolicFIFPerturb,
    not_isRBVerticallyContractive_rbTwoBranchExpanding,
    not_isBanachFIFEndpointJoined_twoSubinterval_expanding⟩

/-- Closed-form identification of the positive `EuclideanSpace ℝ (Fin 2)` witness FIF on $[0, 2]$
as the parabola $t \mapsto (t, t(2 - t))$. -/
theorem univariateBanachFIF_twoSubinterval_eq {t : ℝ}
    (ht : t ∈ Icc (parabolicFIFNodes 0) (parabolicFIFNodes (Fin.last 2))) :
    univariateBanachFIF strictMono_parabolicFIFNodes isRBVerticallyContractive_parabolicFIFScale
      continuousOn_parabolicFIFPerturb isBanachFIFEndpointJoined_twoSubinterval t =
      WithLp.toLp 2 ![t, t * (2 - t)] := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, x * (2 - x)]
  have hφ_cont : ContinuousOn φ
      (Icc (parabolicFIFNodes 0) (parabolicFIFNodes (Fin.last 2))) := by
    refine Continuous.continuousOn ?_
    have hpi : Continuous (fun x : ℝ ↦ (fun j : Fin 2 ↦ ![x, x * (2 - x)] j)) :=
      continuous_pi fun j ↦ by fin_cases j <;> fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi
  have hfunc : ∀ i : Fin 2, ∀ s ∈ Icc (parabolicFIFNodes 0) (parabolicFIFNodes (Fin.last 2)),
      φ (fifSubMap parabolicFIFNodes i s) =
        parabolicFIFScale i • φ s + parabolicFIFPerturb i s := by
    intro i s _
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [φ, fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, parabolicFIFNodes,
        parabolicFIFScale, parabolicFIFPerturb, Fin.last] <;> ring
  have heq := (eqOn_univariateBanachFIF_iff strictMono_parabolicFIFNodes
    isRBVerticallyContractive_parabolicFIFScale continuousOn_parabolicFIFPerturb
    isBanachFIFEndpointJoined_twoSubinterval hφ_cont).mpr hfunc
  exact (heq ht).symm

/-- Non-vacuity witness instantiating `Dynamics.ShearedGraphSpace`,
`Dynamics.ShearedGraphSpace.biLipschitzWith_toProd`, and
`Dynamics.contractingWith_shearedFIFBranch` on `M = 2`, `E = EuclideanSpace ℝ (Fin 2)` for the
parabolic fractal interpolation function $h(t) = (t, t(2 - t))$ on $[0, 2]$ with contraction
factor $1 / 2$. -/
theorem exists_contractingWith_shearedFIFBranch :
    ∃ (p : Fin 3 → ℝ) (hp : StrictMono p) (α : Fin 2 → ℝ)
      (V : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (h : Icc (p 0) (p (Fin.last 2)) → EuclideanSpace ℝ (Fin 2)),
      BiLipschitzWith 5 3 (ShearedGraphSpace.toProd (E := EuclideanSpace ℝ (Fin 2))
        (a := p 0) (b := p (Fin.last 2)) (h := h)) ∧
      (∀ i : Fin 2, ContractingWith (1 / 2 : ℝ≥0) (shearedFIFBranch hp α V h i)) := by
  let h : Icc (parabolicFIFNodes 0) (parabolicFIFNodes (Fin.last 2)) →
      EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ univariateBanachFIF strictMono_parabolicFIFNodes
      isRBVerticallyContractive_parabolicFIFScale continuousOn_parabolicFIFPerturb
      isBanachFIFEndpointJoined_twoSubinterval t.val
  have hh_eq (t : Icc (parabolicFIFNodes 0) (parabolicFIFNodes (Fin.last 2))) :
      h t = WithLp.toLp 2 ![t.val, t.val * (2 - t.val)] :=
    univariateBanachFIF_twoSubinterval_eq t.property
  have hh_lip : LipschitzWith 3 h := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [← sq_le_sq₀ dist_nonneg (by positivity), hh_eq t₁, hh_eq t₂,
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, mul_pow, NNReal.coe_ofNat, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have ht1 : 0 ≤ t₁.val ∧ t₁.val ≤ 2 := by simpa [parabolicFIFNodes, Fin.last] using t₁.property
    have ht2 : 0 ≤ t₂.val ∧ t₂.val ≤ 2 := by simpa [parabolicFIFNodes, Fin.last] using t₂.property
    have hsum_abs : |2 - (t₁.val + t₂.val)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum_sq : (2 - (t₁.val + t₂.val)) ^ 2 ≤ 4 := by
      nlinarith [sq_abs (2 - (t₁.val + t₂.val))]
    have hfac : t₁.val * (2 - t₁.val) - t₂.val * (2 - t₂.val) =
        (t₁.val - t₂.val) * (2 - (t₁.val + t₂.val)) := by
      ring
    rw [hfac, mul_pow]
    nlinarith [sq_nonneg (t₁.val - t₂.val)]
  have hb : BiLipschitzWith 5 3 (ShearedGraphSpace.toProd (E := EuclideanSpace ℝ (Fin 2))
      (a := parabolicFIFNodes 0) (b := parabolicFIFNodes (Fin.last 2)) (h := h)) := by
    convert ShearedGraphSpace.biLipschitzWith_toProd hh_lip <;> norm_num
  refine ⟨parabolicFIFNodes, strictMono_parabolicFIFNodes, parabolicFIFScale, parabolicFIFPerturb,
    h, hb, fun i ↦ ?_⟩
  have hcon := contractingWith_shearedFIFBranch_of_two_le (by norm_num : 2 ≤ 2)
    strictMono_parabolicFIFNodes (α := parabolicFIFScale) (V := parabolicFIFPerturb)
    (h := h) (i := i) (isRBVerticallyContractive_parabolicFIFScale.abs_lt_one i) fun t ↦
      univariateBanachFIF_fifSubMap_eq strictMono_parabolicFIFNodes
        isRBVerticallyContractive_parabolicFIFScale continuousOn_parabolicFIFPerturb
        isBanachFIFEndpointJoined_twoSubinterval i t.property
  have hconst : Real.toNNReal (max (fifScaleCoeff parabolicFIFNodes i)
      |parabolicFIFScale i|) = (1 / 2 : ℝ≥0) := by
    ext
    have hmax : max (fifScaleCoeff parabolicFIFNodes i) |parabolicFIFScale i| = 1 / 2 := by
      fin_cases i <;> simp [fifScaleCoeff_apply, parabolicFIFNodes, parabolicFIFScale,
        Fin.last] <;> norm_num
    rw [Real.coe_toNNReal _ (by rw [hmax]; norm_num), hmax]
    norm_num
  simpa only [hconst] using hcon

end BanachWitnesses

end Dynamics
