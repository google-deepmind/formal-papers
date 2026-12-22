module

public import PaperLib.Geometry.Group.Acylindrical
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Geometry.Metric.MorseStability

/-!
# Isometric Actions on Gromov Boundaries and North–South Dynamics

This module develops the topological dynamics of isometric group actions on sequential Gromov
boundaries $\partial_\infty X$ and compactifications $\overline{X} = X \sqcup \partial_\infty X$
of arbitrary (possibly non-proper) Gromov hyperbolic pseudometric and geodesic spaces. It builds
induced actions by homeomorphisms, boundary fixed-point sets, orbital limit sets, the double-step
loxodromic criterion, loxodromic endpoints $g^{\pm\infty}$, North–South contraction, and the
loxodromic product lemma.

## Main declarations

- `MulAction.instMulActionGromovBoundary`, `MulAction.instMulActionGromovCompactification`,
  `MulAction.gromovBoundaryHomeomorph`, `MulAction.gromovCompactificationHomeomorph`,
  `MulAction.extGromovProduct_le_smul`, `MulAction.extGromovProduct_smul_le`:
  induced isometric group actions by homeomorphisms on `Metric.GromovBoundary o` and
  `Metric.GromovCompactification o`, and quasi-invariance of `Metric.extGromovProduct`.
- `MulAction.boundaryFixSet`, `MulAction.limitSet`, `MulAction.limitSet_eq_univ_of_cobounded`:
  boundary fixed-point sets and the orbital limit set $\Lambda G \subseteq \partial_\infty X$.
- `MulAction.isLoxodromic_of_dist_sq_gt_two_mul`, `MulAction.isLoxodromic_of_dist_sq_gt`,
  `MulAction.IsLoxodromic.isGromovSeq_pow`, `MulAction.IsLoxodromic.posFix`,
  `MulAction.IsLoxodromic.negFix`, `MulAction.IsLoxodromic.posFix_ne_negFix`,
  `MulAction.IsLoxodromic.exists_forall_smul_mem_gromovNbhd`,
  `MulAction.IsLoxodromic.exists_forall_smul_mem_open`,
  `MulAction.IsLoxodromic.boundaryFixSet_eq_pair`,
  `MulAction.boundaryFixSet_zpow_of_ne_zero`,
  `MulAction.IsLoxodromic.exists_isLoxodromic_mul_pow`:
  double-step loxodromic criteria, attracting/repelling endpoints $g^{\pm\infty}$, North–South
  contraction on $\overline{X}$, fixed-point classification, and loxodromic products $h g^n$.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace MulAction

/-! ### 1. Induced Action by Homeomorphisms, Boundary Fixed Sets, and Limit Set -/

section BoundaryAction

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

private lemma gromovProduct_smul_ge (o : X) (g : G) (x y : X) :
    Metric.gromovProduct o x y - dist o (g • o) ≤
      Metric.gromovProduct o (g • x) (g • y) := by
  have h1 : dist o x - dist o (g • x) ≤ dist o (g • o) := by
    have ht := dist_triangle (g • o) o (g • x)
    rw [dist_smul, dist_comm (g • o) o] at ht; linarith
  have h2 : dist o y - dist o (g • y) ≤ dist o (g • o) := by
    have ht := dist_triangle (g • o) o (g • y)
    rw [dist_smul, dist_comm (g • o) o] at ht; linarith
  have hxy : dist (g • x) (g • y) = dist x y := dist_smul g x y
  linarith [Metric.gromovProduct_eq o x y, Metric.gromovProduct_eq o (g • x) (g • y)]

/-- Isometric group action preserves Gromov-convergent sequences. -/
theorem isGromovSeq_smul {o : X} (g : G) {u : ℕ → X} (hu : Metric.IsGromovSeq o u) :
    Metric.IsGromovSeq o (fun n ↦ g • u n) := fun M ↦
  let ⟨N, hN⟩ := hu (M + dist o (g • o))
  ⟨N, fun m hm n hn ↦ by linarith [hN m hm n hn, gromovProduct_smul_ge o g (u m) (u n)]⟩

/-- Isometric group action preserves equivalence of Gromov-convergent sequences. -/
theorem gromovSeqEquiv_smul {o : X} (g : G) {u v : ℕ → X} (huv : Metric.GromovSeqEquiv o u v) :
    Metric.GromovSeqEquiv o (fun n ↦ g • u n) (fun n ↦ g • v n) := fun M ↦
  let ⟨N, hN⟩ := huv (M + dist o (g • o))
  ⟨N, fun m hm n hn ↦ by linarith [hN m hm n hn, gromovProduct_smul_ge o g (u m) (v n)]⟩

variable [Metric.IsGromovHyperbolic X]

/-- Isometric group action on `X` induces a group action on `Metric.GromovBoundary o`. -/
instance instMulActionGromovBoundary (o : X) : MulAction G (Metric.GromovBoundary o) where
  smul g := Quotient.map (fun s ↦ ⟨fun n ↦ g • s.val n, isGromovSeq_smul g s.property⟩)
    (fun _ _ h ↦ gromovSeqEquiv_smul g h)
  one_smul ξ := by
    induction ξ using Metric.GromovBoundary.ind with
    | h u hu =>
      change Metric.GromovBoundary.mk (fun n ↦ (1 : G) • u n) _ = Metric.GromovBoundary.mk u hu
      simp only [one_smul]
  mul_smul g h ξ := by
    induction ξ using Metric.GromovBoundary.ind with
    | h u hu =>
      change Metric.GromovBoundary.mk (fun n ↦ (g * h) • u n) _ =
        Metric.GromovBoundary.mk (fun n ↦ g • (h • u n)) _
      simp only [mul_smul]

/-- Action of `g : G` on a boundary point `Metric.GromovBoundary.mk u hu`. -/
@[simp]
theorem smul_gromovBoundary_mk {o : X} (g : G) (u : ℕ → X) (hu : Metric.IsGromovSeq o u) :
    g • Metric.GromovBoundary.mk u hu =
      Metric.GromovBoundary.mk (fun n ↦ g • u n) (isGromovSeq_smul g hu) := rfl

/-- Isometric group action on `X` induces a group action on `Metric.GromovCompactification o`. -/
instance instMulActionGromovCompactification (o : X) :
    MulAction G (Metric.GromovCompactification o) where
  smul g z := match Metric.GromovCompactification.equivSum o z with
    | Sum.inl x => Metric.GromovCompactification.inl o (g • x)
    | Sum.inr ξ => Metric.GromovCompactification.inr o (g • ξ)
  one_smul z := by
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩ <;>
      [change Metric.GromovCompactification.inl o ((1 : G) • x) = _;
       change Metric.GromovCompactification.inr o ((1 : G) • ξ) = _] <;> simp only [one_smul]
  mul_smul g h z := by
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩ <;>
      [change Metric.GromovCompactification.inl o ((g * h) • x) =
        Metric.GromovCompactification.inl o (g • (h • x));
       change Metric.GromovCompactification.inr o ((g * h) • ξ) =
        Metric.GromovCompactification.inr o (g • (h • ξ))] <;> simp only [mul_smul]

@[simp]
theorem smul_inl {o : X} (g : G) (x : X) :
    g • Metric.GromovCompactification.inl o x =
      Metric.GromovCompactification.inl o (g • x) := rfl

@[simp]
theorem smul_inr {o : X} (g : G) (ξ : Metric.GromovBoundary o) :
    g • Metric.GromovCompactification.inr o ξ =
      Metric.GromovCompactification.inr o (g • ξ) := rfl

omit [Metric.IsGromovHyperbolic X] in
private lemma seqPairLiminf_le_smul (o : X) (g : G) (u v : ℕ → X) :
    Metric.seqPairLiminf o u v ≤
      Metric.seqPairLiminf o (fun n ↦ g • u n) (fun n ↦ g • v n) +
        ENNReal.ofReal (dist o (g • o)) := by
  refine iSup_le fun N ↦ le_of_forall_lt_imp_le_of_dense fun (s : ℝ≥0∞) hs ↦
    tsub_le_iff_right.mp (Metric.le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦
      tsub_le_iff_right.mpr ?_⟩)
  have hm' := hs.le.trans (iInf_le_of_le m (iInf_le _ hm) |>.trans (iInf_le_of_le n (iInf_le _ hn)))
  have hadd := ENNReal.ofReal_le_ofReal (by linarith [gromovProduct_smul_ge o g (u m) (v n)] :
    Metric.gromovProduct o (u m) (v n) ≤
      Metric.gromovProduct o (g • u m) (g • v n) + dist o (g • o))
  rw [ENNReal.ofReal_add (Metric.gromovProduct_nonneg o _ _) dist_nonneg] at hadd
  exact hm'.trans hadd

private lemma isRep_smul {o : X} (g : G) {z : Metric.GromovCompactification o} {u : ℕ → X}
    (hu : Metric.GromovCompactification.IsRep o z u) :
    Metric.GromovCompactification.IsRep o (g • z) (fun n ↦ g • u n) := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · rw [Metric.GromovCompactification.isRep_inl_iff] at hu; subst hu; rfl
  · obtain ⟨hu', rfl⟩ := hu; exact ⟨isGromovSeq_smul g hu', rfl⟩

/-- Quasi-invariance of the extended Gromov product under isometric group actions. -/
theorem extGromovProduct_le_smul (o : X) (g : G) (z w : Metric.GromovCompactification o) :
    Metric.extGromovProduct o z w ≤
      Metric.extGromovProduct o (g • z) (g • w) + ENNReal.ofReal (dist o (g • o)) :=
  iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun v ↦ iSup_le fun hv ↦
    (seqPairLiminf_le_smul o g u v).trans
      (add_le_add (Metric.seqPairLiminf_le_extGromovProduct (isRep_smul g hu) (isRep_smul g hv))
        le_rfl)

/-- Upper bound for `extGromovProduct o (g • z) (g • w)` in terms of
`extGromovProduct o z w`. -/
theorem extGromovProduct_smul_le (o : X) (g : G) (z w : Metric.GromovCompactification o) :
    Metric.extGromovProduct o (g • z) (g • w) ≤
      Metric.extGromovProduct o z w + ENNReal.ofReal (dist o (g • o)) := by
  have h := extGromovProduct_le_smul o g⁻¹ (g • z) (g • w)
  rw [inv_smul_smul, inv_smul_smul,
    show dist o (g⁻¹ • o) = dist o (g • o) by
      rw [← dist_smul g o (g⁻¹ • o), smul_inv_smul, dist_comm]] at h
  exact h

/-- Continuity of left multiplication by `g : G` on `Metric.GromovCompactification o`. -/
theorem continuous_smul_gromovCompactification (o : X) (g : G) :
    Continuous (fun z : Metric.GromovCompactification o ↦ g • z) := by
  refine continuous_def.mpr fun U hU ↦
    Metric.isOpen_gromovCompactification_iff.mpr ⟨?_, fun ξ hξ ↦ ?_⟩
  · have hpre : Metric.GromovCompactification.inl o ⁻¹' ((g • ·) ⁻¹' U) =
        (g • ·) ⁻¹' (Metric.GromovCompactification.inl o ⁻¹' U) := rfl
    rw [hpre]
    exact hU.1.preimage (isometry_smul X g).continuous
  · obtain ⟨r, hr⟩ := hU.2 (g • ξ) hξ
    refine ⟨max r 0 + dist o (g • o), fun z hz ↦ ?_⟩
    rw [Metric.mem_gromovNbhd_iff] at hz
    have hlt : ENNReal.ofReal (max r 0) + ENNReal.ofReal (dist o (g • o)) <
        Metric.extGromovProduct o (g • z) (Metric.GromovCompactification.inr o (g • ξ)) +
          ENNReal.ofReal (dist o (g • o)) := by
      rw [← ENNReal.ofReal_add (le_max_right r 0) dist_nonneg]
      exact hz.trans_le (by simpa only [smul_inr] using
        extGromovProduct_le_smul o g z (Metric.GromovCompactification.inr o ξ))
    have hlt' := (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hlt
    exact hr (Metric.gromovNbhd_anti (g • ξ) (le_max_left r 0) hlt')

/-- Left multiplication by `g : G` as a self-homeomorphism of `Metric.GromovCompactification o`. -/
def gromovCompactificationHomeomorph (o : X) (g : G) :
    Metric.GromovCompactification o ≃ₜ Metric.GromovCompactification o where
  toFun z := g • z
  invFun z := g⁻¹ • z
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  continuous_toFun := continuous_smul_gromovCompactification o g
  continuous_invFun := continuous_smul_gromovCompactification o g⁻¹

@[simp]
theorem gromovCompactificationHomeomorph_apply (o : X) (g : G)
    (z : Metric.GromovCompactification o) :
    gromovCompactificationHomeomorph o g z = g • z := rfl

@[simp]
theorem gromovCompactificationHomeomorph_symm_apply (o : X) (g : G)
    (z : Metric.GromovCompactification o) :
    (gromovCompactificationHomeomorph o g).symm z = g⁻¹ • z := rfl

@[simp]
theorem gromovCompactificationHomeomorph_one (o : X) :
    gromovCompactificationHomeomorph o (1 : G) = Homeomorph.refl _ := by ext z; simp

/-- Multiplicativity of `MulAction.gromovCompactificationHomeomorph`. -/
theorem gromovCompactificationHomeomorph_mul (o : X) (g h : G) :
    gromovCompactificationHomeomorph o (g * h) =
      (gromovCompactificationHomeomorph o h).trans (gromovCompactificationHomeomorph o g) := by
  ext z; simp [mul_smul]

/-- Continuity of left multiplication by `g : G` on `Metric.GromovBoundary o`. -/
theorem continuous_smul_gromovBoundary (o : X) (g : G) :
    Continuous (fun ξ : Metric.GromovBoundary o ↦ g • ξ) := by
  rw [(Metric.isClosedEmbedding_inr o).isInducing.continuous_iff]
  exact (continuous_smul_gromovCompactification o g).comp
    (Metric.isClosedEmbedding_inr o).continuous

/-- Left multiplication by `g : G` as a self-homeomorphism of `Metric.GromovBoundary o`. -/
def gromovBoundaryHomeomorph (o : X) (g : G) :
    Metric.GromovBoundary o ≃ₜ Metric.GromovBoundary o where
  toFun ξ := g • ξ
  invFun ξ := g⁻¹ • ξ
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  continuous_toFun := continuous_smul_gromovBoundary o g
  continuous_invFun := continuous_smul_gromovBoundary o g⁻¹

@[simp]
theorem gromovBoundaryHomeomorph_apply (o : X) (g : G) (ξ : Metric.GromovBoundary o) :
    gromovBoundaryHomeomorph o g ξ = g • ξ := rfl

@[simp]
theorem gromovBoundaryHomeomorph_symm_apply (o : X) (g : G) (ξ : Metric.GromovBoundary o) :
    (gromovBoundaryHomeomorph o g).symm ξ = g⁻¹ • ξ := rfl

@[simp]
theorem gromovBoundaryHomeomorph_one (o : X) :
    gromovBoundaryHomeomorph o (1 : G) = Homeomorph.refl _ := by ext ξ; simp

/-- Multiplicativity of `MulAction.gromovBoundaryHomeomorph`. -/
theorem gromovBoundaryHomeomorph_mul (o : X) (g h : G) :
    gromovBoundaryHomeomorph o (g * h) =
      (gromovBoundaryHomeomorph o h).trans (gromovBoundaryHomeomorph o g) := by
  ext ξ; simp [mul_smul]

/-- Continuous constant-scalar multiplication on `Metric.GromovBoundary o`. -/
instance instContinuousConstSMulGromovBoundary (o : X) :
    ContinuousConstSMul G (Metric.GromovBoundary o) := ⟨continuous_smul_gromovBoundary o⟩

/-- Continuous constant-scalar multiplication on `Metric.GromovCompactification o`. -/
instance instContinuousConstSMulGromovCompactification (o : X) :
    ContinuousConstSMul G (Metric.GromovCompactification o) :=
  ⟨continuous_smul_gromovCompactification o⟩

/-! #### Boundary Fixed-Point Sets -/

/-- Fixed-point set `{p ∈ ∂_∞ X | g • p = p}` of an element `g : G` on
`Metric.GromovBoundary o`. -/
def boundaryFixSet (o : X) (g : G) : Set (Metric.GromovBoundary o) :=
  {p : Metric.GromovBoundary o | g • p = p}

/-- Definitional unfolding of `MulAction.boundaryFixSet`. -/
theorem boundaryFixSet_def (o : X) (g : G) :
    boundaryFixSet o g = {p : Metric.GromovBoundary o | g • p = p} := rfl

@[simp, grind =]
theorem mem_boundaryFixSet_iff {o : X} {g : G} {p : Metric.GromovBoundary o} :
    p ∈ boundaryFixSet o g ↔ g • p = p := Iff.rfl

/-- The boundary fixed-point set `MulAction.boundaryFixSet o g` is closed in
`Metric.GromovBoundary o`. -/
theorem isClosed_boundaryFixSet (o : X) (g : G) : IsClosed (boundaryFixSet o g) :=
  isClosed_eq (continuous_const_smul g) continuous_id

/-- Conjugation equivariance of `MulAction.boundaryFixSet`. -/
theorem boundaryFixSet_conj (o : X) (h g : G) :
    boundaryFixSet o (h * g * h⁻¹) = h • boundaryFixSet o g := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem, mem_boundaryFixSet_iff, mem_boundaryFixSet_iff,
    mul_smul, mul_smul]
  exact ⟨fun hp ↦ by rw [← inv_smul_smul h (g • h⁻¹ • p), hp],
    fun hp ↦ by rw [hp, smul_inv_smul]⟩

/-- Inversion invariance of `MulAction.boundaryFixSet`. -/
@[simp]
theorem boundaryFixSet_inv (o : X) (g : G) : boundaryFixSet o g⁻¹ = boundaryFixSet o g := by
  ext p; rw [mem_boundaryFixSet_iff, mem_boundaryFixSet_iff]
  exact ⟨fun hp ↦ (inv_smul_eq_iff.mp hp).symm, fun hp ↦ inv_smul_eq_iff.mpr hp.symm⟩

/-- Every point fixed by `g` is fixed by every integer power `g ^ k`. -/
theorem boundaryFixSet_subset_boundaryFixSet_zpow (o : X) (g : G) (k : ℤ) :
    boundaryFixSet o g ⊆ boundaryFixSet o (g ^ k) := fun p hp ↦ by
  rw [mem_boundaryFixSet_iff] at hp ⊢
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [zpow_add_one, mul_smul, hp, ih]
  | pred _ ih => rw [zpow_sub_one, mul_smul, inv_smul_eq_iff.mpr hp.symm, ih]

end BoundaryAction

/-! #### Limit Set -/

section LimitSet

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [Metric.IsGromovHyperbolic X]

variable (G) in
/-- Limit set $\Lambda G \subseteq \partial_\infty X$, defined as the boundary accumulation points
of the orbit `G • o` inside `Metric.GromovCompactification o`. -/
def limitSet (o : X) : Set (Metric.GromovBoundary o) :=
  Metric.GromovCompactification.inr o ⁻¹'
    closure (Set.range fun g : G ↦ Metric.GromovCompactification.inl o (g • o))

variable (G) in
/-- Definitional unfolding of `MulAction.limitSet`. -/
theorem limitSet_def (o : X) :
    limitSet G o = Metric.GromovCompactification.inr o ⁻¹'
      closure (Set.range fun g : G ↦ Metric.GromovCompactification.inl o (g • o)) := rfl

@[simp, grind =]
theorem mem_limitSet_iff {o : X} {ξ : Metric.GromovBoundary o} :
    ξ ∈ limitSet G o ↔ Metric.GromovCompactification.inr o ξ ∈
      closure (Set.range fun g : G ↦ Metric.GromovCompactification.inl o (g • o)) := Iff.rfl

/-- Sequential characterization of `MulAction.limitSet`. -/
theorem mem_limitSet_iff_exists_seq {o : X} {ξ : Metric.GromovBoundary o} :
    ξ ∈ limitSet G o ↔
      ∃ u : ℕ → G, Tendsto (fun n ↦ Metric.GromovCompactification.inl o (u n • o))
        atTop (𝓝 (Metric.GromovCompactification.inr o ξ)) := by
  refine ⟨fun hξ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmem : ∀ n : ℕ, ∃ g : G, Metric.GromovCompactification.inl o (g • o) ∈
        Metric.gromovNbhd o ξ (n : ℝ) := fun n ↦ by
      obtain ⟨z, hz1, g, rfl⟩ := mem_closure_iff_nhds.mp hξ (Metric.gromovNbhd o ξ (n : ℝ))
        (Metric.gromovNbhd_mem_nhds o ξ (n : ℝ))
      exact ⟨g, hz1⟩
    choose u hu using hmem
    refine ⟨u, Metric.tendsto_inr_iff.mpr
      (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_)⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h1 : (r : ℝ≥0∞) ≤ ENNReal.ofReal (n : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hN.trans (Nat.cast_le.mpr hn))
    exact lt_of_le_of_lt h1 (hu n)
  · exact mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)

/-- The limit set `MulAction.limitSet G o` is closed in `Metric.GromovBoundary o`. -/
theorem isClosed_limitSet (o : X) : IsClosed (limitSet G o) :=
  isClosed_closure.preimage (Metric.isClosedEmbedding_inr o).continuous

/-- If the action of `G` on `X` is cobounded, then `MulAction.limitSet G o` is the entire
boundary `Set.univ`. -/
theorem limitSet_eq_univ_of_cobounded {o : X}
    (hcob : ∃ D : ℝ, ∀ x : X, ∃ g : G, dist (g • o) x ≤ D) :
    limitSet G o = Set.univ := by
  obtain ⟨D, hD⟩ := hcob
  refine eq_univ_iff_forall.mpr fun ξ ↦ ?_
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
  choose g hg using fun n ↦ hD (u n)
  have hequiv : Metric.GromovSeqEquiv o (fun n ↦ g n • o) u := fun M ↦ by
    obtain ⟨N, hN⟩ := hu (M + D)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := Metric.gromovProduct_sub_le_dist o (u m) (g m • o) (u n)
    linarith [hN m hm n hn, dist_comm (g m • o) (u m), hg m]
  exact mem_limitSet_iff_exists_seq.mpr
    ⟨g, Metric.tendsto_inl_inr_iff.mpr ⟨hequiv.isGromovSeq_left,
      (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr hequiv⟩⟩

variable [IsIsometricSMul G X]

/-- Invariance of `MulAction.limitSet` under the group action of `G`. -/
@[simp]
theorem smul_limitSet (o : X) (g : G) : g • limitSet G o = limitSet G o := by
  have hmem : ∀ (h : G) {ξ : Metric.GromovBoundary o},
      ξ ∈ limitSet G o → h • ξ ∈ limitSet G o := by
    intro h ξ hξ
    obtain ⟨u, hu⟩ := mem_limitSet_iff_exists_seq.mp hξ
    refine mem_limitSet_iff_exists_seq.mpr ⟨fun n ↦ h * u n, ?_⟩
    have hcont := ((gromovCompactificationHomeomorph o h).continuous.tendsto _).comp hu
    simpa only [Function.comp_def, gromovCompactificationHomeomorph_apply, smul_inl, smul_inr,
      mul_smul] using hcont
  ext ξ
  rw [mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h ↦ by simpa using hmem g h, fun h ↦ hmem g⁻¹ h⟩

/-- Membership equivalence for `g • ξ ∈ MulAction.limitSet G o`. -/
theorem smul_mem_limitSet_iff {o : X} (g : G) {ξ : Metric.GromovBoundary o} :
    g • ξ ∈ limitSet G o ↔ ξ ∈ limitSet G o := by
  conv_lhs => rw [← smul_limitSet o g]
  exact smul_mem_smul_set_iff

end LimitSet

/-! ### 2. Loxodromic Criterion, Boundary Endpoints, and North–South Dynamics -/

section LoxodromicCriterion

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- **Double-step loxodromic criterion**: in a $\delta$-hyperbolic space, if
$\mathrm{dist}(o, g^2 \cdot o) > \mathrm{dist}(o, g \cdot o) + 2\delta$ (and in particular if
$> \mathrm{dist}(o, g \cdot o) + 4\delta$), then $g$ is loxodromic. -/
theorem isLoxodromic_of_dist_sq_gt_two_mul {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) (g : G) (hgt : dist o (g • o) + 2 * δ < dist o ((g ^ 2) • o)) :
    IsLoxodromic X g := by
  let ε : ℝ := dist o ((g ^ 2) • o) - dist o (g • o) - 2 * δ
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hsq : dist (g • o) ((g ^ 2) • o) = dist o (g • o) := by rw [sq, mul_smul, dist_smul]
  have hstep : ∀ n : ℕ,
      ε ≤ dist o ((g ^ (n + 1)) • o) - dist o ((g ^ n) • o) := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, one_smul, dist_self, sub_zero, Nat.zero_add, pow_one]
      linarith [dist_triangle o (g • o) ((g ^ 2) • o), hδ.nonneg]
    | succ k ih =>
      have hgp := hδ.le_gromovProduct (g • o) o ((g ^ (k + 2)) • o) ((g ^ 2) • o)
      have h1 : dist (g • o) ((g ^ (k + 2)) • o) = dist o ((g ^ (k + 1)) • o) := by
        rw [pow_succ', mul_smul, dist_smul]
      have h3 : dist ((g ^ (k + 2)) • o) ((g ^ 2) • o) = dist o ((g ^ k) • o) := by
        rw [show (g ^ (k + 2)) • o = (g ^ 2) • ((g ^ k) • o) by
          rw [← mul_smul, ← pow_add, add_comm 2 k], dist_smul, dist_comm]
      have h02 : 2 * Metric.gromovProduct (g • o) o ((g ^ 2) • o) =
          dist o (g • o) - 2 * δ - ε := by
        rw [Metric.gromovProduct_eq, dist_comm (g • o) o, hsq]; dsimp only [ε]; ring
      have h0n : 2 * Metric.gromovProduct (g • o) o ((g ^ (k + 2)) • o) =
          dist o (g • o) + dist o ((g ^ (k + 1)) • o) - dist o ((g ^ (k + 2)) • o) := by
        rw [Metric.gromovProduct_eq, dist_comm (g • o) o, h1]; ring
      have hn2 : 2 * Metric.gromovProduct (g • o) ((g ^ (k + 2)) • o) ((g ^ 2) • o) =
          dist o ((g ^ (k + 1)) • o) + dist o (g • o) - dist o ((g ^ k) • o) := by
        rw [Metric.gromovProduct_eq, h1, hsq, h3]; ring
      rcases min_le_iff.mp (by linarith :
          min (Metric.gromovProduct (g • o) o ((g ^ (k + 2)) • o))
            (Metric.gromovProduct (g • o) ((g ^ (k + 2)) • o) ((g ^ 2) • o)) ≤
            Metric.gromovProduct (g • o) o ((g ^ 2) • o) + δ) with hA | hB
      · linarith
      · exfalso; linarith
  have hlinear : ∀ n : ℕ, (n : ℝ) * ε ≤ dist o ((g ^ n) • o) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith [hstep k]
  refine ⟨o, lt_of_lt_of_le hε (le_csInf (Set.range_nonempty _) ?_)⟩
  rintro _ ⟨n, rfl⟩
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))).mpr
    (by simpa [mul_comm] using hlinear (n + 1))

/-- **Double-step loxodromic criterion ($4\delta$-threshold)**: if
$\mathrm{dist}(o, g^2 \cdot o) > \mathrm{dist}(o, g \cdot o) + 4\delta$, then $g$ is loxodromic. -/
theorem isLoxodromic_of_dist_sq_gt {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) (g : G) (hgt : dist o (g • o) + 4 * δ < dist o ((g ^ 2) • o)) :
    IsLoxodromic X g :=
  isLoxodromic_of_dist_sq_gt_two_mul hδ o g (by linarith [hδ.nonneg])

end LoxodromicCriterion

section LoxodromicEndpoints

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

omit [TauCeti.IsGeodesicSpace X] in
private lemma isDiscreteQuasiGeodesic_pow_exists_morse {g : G} (hg : IsLoxodromic X g) (o : X) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (a b : ℤ), a ≤ b →
      ∀ (γ : ℝ → X), TauCeti.IsGeodesicSegment γ ((g ^ a) • o) ((g ^ b) • o) →
        ∀ k : ℤ, a ≤ k → k ≤ b →
          ∃ t ∈ Icc (0 : ℝ) 1, dist ((g ^ k) • o) (γ t) ≤ H := by
  let L₀ : ℝ := max 1 (max (stableTranslationLength o g)⁻¹ (dist o (g • o)))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  obtain ⟨H, hH, hmorse⟩ :=
    Metric.IsGromovHyperbolic.morse_stability_discrete (X := X) hL₀ le_rfl
  refine ⟨H, hH, fun a b hab γ hγ k hak hkb ↦ ?_⟩
  have hpos := hg.stableTranslationLength_pos o
  have hdqg : Metric.IsDiscreteQuasiGeodesic L₀ 0 (Int.natAbs (b - a))
      (fun i : ℕ ↦ (g ^ (a + (i : ℤ))) • o) := by
    refine ⟨hL₀, le_rfl, fun i _ j _ ↦ ?_⟩
    have hdist : dist ((g ^ (a + (i : ℤ))) • o) ((g ^ (a + (j : ℤ))) • o) =
        dist o ((g ^ ((j : ℤ) - (i : ℤ))) • o) := by
      rw [← dist_smul (g ^ (a + (i : ℤ)))⁻¹ _ _, inv_smul_smul, ← mul_smul, ← zpow_neg,
        ← zpow_add]
      congr 2; abel_nf
    have habs : |((i : ℝ) - (j : ℝ))| = |(((j : ℤ) - (i : ℤ) : ℤ) : ℝ)| := by
      rw [abs_sub_comm, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [hdist, sub_zero, add_zero, habs]
    have hnn : 0 ≤ |(((j : ℤ) - (i : ℤ) : ℤ) : ℝ)| := abs_nonneg _
    have hLinv : L₀⁻¹ ≤ stableTranslationLength o g := by
      rw [← inv_inv (stableTranslationLength o g)]
      exact inv_anti₀ (inv_pos.mpr hpos) ((le_max_left _ _).trans (le_max_right _ _))
    have hD : dist o (g • o) ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨by nlinarith [mul_stableTranslationLength_le_dist_zpow o g ((j : ℤ) - (i : ℤ))],
      by nlinarith [dist_zpow_smul_le_mul_dist o g ((j : ℤ) - (i : ℤ))]⟩
  have hγ' : TauCeti.IsGeodesicSegment γ ((g ^ (a + ((0 : ℕ) : ℤ))) • o)
      ((g ^ (a + ((Int.natAbs (b - a) : ℕ) : ℤ))) • o) := by
    rwa [show (g ^ (a + ((0 : ℕ) : ℤ))) • o = (g ^ a) • o by simp,
      show (g ^ (a + ((Int.natAbs (b - a) : ℕ) : ℤ))) • o = (g ^ b) • o by
        rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hab), add_sub_cancel]]
  obtain ⟨t, ht, hdt⟩ :=
    (hmorse (Int.natAbs (b - a)) _ γ hdqg hγ').2 (Int.natAbs (k - a)) (by omega)
  rw [show a + ((Int.natAbs (k - a) : ℕ) : ℤ) = k by
    rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hak), add_sub_cancel]] at hdt
  exact ⟨t, ht, hdt⟩

private lemma gromovProduct_pow_ge_of_le {g : G} (hg : IsLoxodromic X g) (o : X) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ m n : ℕ, m ≤ n →
      (m : ℝ) * stableTranslationLength o g - H ≤
        Metric.gromovProduct o ((g ^ m) • o) ((g ^ n) • o) := by
  obtain ⟨H, hH, hmorse⟩ := isDiscreteQuasiGeodesic_pow_exists_morse hg o
  refine ⟨H, hH, fun m n hmn ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o ((g ^ n) • o)
  obtain ⟨t, ht, hdt⟩ := hmorse 0 (n : ℤ) (Int.natCast_nonneg n) γ
    (by simpa only [zpow_zero, one_smul, zpow_natCast] using hγ) (m : ℤ)
    (Int.natCast_nonneg m) (Int.ofNat_le.mpr hmn)
  rw [zpow_natCast] at hdt
  have hsum : dist o (γ t) + dist (γ t) ((g ^ n) • o) = dist o ((g ^ n) • o) := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
  have hgp :
      dist o ((g ^ m) • o) - H ≤ Metric.gromovProduct o ((g ^ m) • o) ((g ^ n) • o) := by
    have ht1 := dist_triangle o (γ t) ((g ^ m) • o); rw [dist_comm (γ t) _] at ht1
    linarith [ht1, dist_triangle ((g ^ m) • o) (γ t) ((g ^ n) • o),
      Metric.gromovProduct_eq o ((g ^ m) • o) ((g ^ n) • o)]
  exact (sub_le_sub_right (mul_stableTranslationLength_le_dist_pow o g m) H).trans hgp

/-- The forward cyclic orbit $n \mapsto g^n \cdot o$ of a loxodromic element is Gromov-convergent
for any basepoint $o \in X$. -/
theorem IsLoxodromic.isGromovSeq_pow {g : G} (hg : IsLoxodromic X g) (o : X) :
    Metric.IsGromovSeq o (fun n : ℕ ↦ (g ^ n) • o) := by
  obtain ⟨H, _, hgp⟩ := gromovProduct_pow_ge_of_le hg o
  have hτ := hg.stableTranslationLength_pos o
  intro M
  obtain ⟨N, hN⟩ := exists_nat_ge ((M + H) / stableTranslationLength o g)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmin : (min m n : ℝ) * stableTranslationLength o g - H ≤
      Metric.gromovProduct o ((g ^ m) • o) ((g ^ n) • o) := by
    rcases le_total m n with hmn | hnm
    · simpa only [Nat.cast_min, min_eq_left (Nat.cast_le.mpr hmn)] using hgp m n hmn
    · rw [Metric.gromovProduct_comm]
      simpa only [Nat.cast_min, min_eq_right (Nat.cast_le.mpr hnm)] using hgp n m hnm
  have hle : M + H ≤ (min m n : ℝ) * stableTranslationLength o g :=
    (div_le_iff₀ hτ).mp (hN.trans (by exact_mod_cast le_min hm hn))
  linarith

/-- Attracting boundary fixed point $g^\infty \in \partial_\infty X$ of a loxodromic element $g$. -/
def IsLoxodromic.posFix {g : G} (hg : IsLoxodromic X g) (o : X) : Metric.GromovBoundary o :=
  Metric.GromovBoundary.mk (fun n : ℕ ↦ (g ^ n) • o) (hg.isGromovSeq_pow o)

/-- Repelling boundary fixed point $g^{-\infty} \in \partial_\infty X$ of a loxodromic element
$g$, defined as $(g^{-1})^\infty$. -/
def IsLoxodromic.negFix {g : G} (hg : IsLoxodromic X g) (o : X) : Metric.GromovBoundary o :=
  hg.inv.posFix o

/-- Unfolding of `IsLoxodromic.posFix` as a boundary quotient class. -/
theorem IsLoxodromic.posFix_def {g : G} (hg : IsLoxodromic X g) (o : X) :
    hg.posFix o = Metric.GromovBoundary.mk (fun n : ℕ ↦ (g ^ n) • o) (hg.isGromovSeq_pow o) :=
  rfl

/-- Unfolding of `IsLoxodromic.negFix` as `(g⁻¹)^∞`. -/
theorem IsLoxodromic.negFix_def {g : G} (hg : IsLoxodromic X g) (o : X) :
    hg.negFix o = hg.inv.posFix o := rfl

@[simp]
theorem IsLoxodromic.posFix_inv {g : G} (hg : IsLoxodromic X g) (o : X) :
    hg.inv.posFix o = hg.negFix o := rfl

@[simp]
theorem IsLoxodromic.negFix_inv {g : G} (hg : IsLoxodromic X g) (o : X) :
    hg.inv.negFix o = hg.posFix o := by
  rw [IsLoxodromic.negFix, IsLoxodromic.posFix, IsLoxodromic.posFix]
  simp only [inv_inv]

/-- Boundedness of the Gromov product between $(g^m \cdot o)$ and $(g^{-n} \cdot o)$ for a
loxodromic element $g$. -/
private lemma gromovProduct_pow_inv_pow_le {g : G} (hg : IsLoxodromic X g) (o : X) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ m n : ℕ,
      Metric.gromovProduct o ((g ^ m) • o) ((g⁻¹ ^ n) • o) ≤ H := by
  obtain ⟨H, hH, hmorse⟩ := isDiscreteQuasiGeodesic_pow_exists_morse hg o
  refine ⟨H, hH, fun m n ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
    ((g ^ (-(n : ℤ))) • o) ((g ^ (m : ℤ)) • o)
  obtain ⟨t, ht, hdt⟩ := hmorse (-(n : ℤ)) (m : ℤ) (by omega) γ hγ 0 (by omega) (by omega)
  rw [zpow_zero, one_smul] at hdt
  have hsum : dist ((g ^ (-(n : ℤ))) • o) (γ t) + dist (γ t) ((g ^ (m : ℤ)) • o) =
      dist ((g ^ (-(n : ℤ))) • o) ((g ^ (m : ℤ)) • o) := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
  have htri1 := dist_triangle o (γ t) ((g ^ (-(n : ℤ))) • o)
  have htri2 := dist_triangle o (γ t) ((g ^ (m : ℤ)) • o)
  rw [dist_comm (γ t) _] at htri1
  have hinv : (g⁻¹ ^ n) • o = (g ^ (-(n : ℤ))) • o := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [← hinv] at htri1 hsum
  rw [zpow_natCast] at htri2 hsum
  have hgp := Metric.gromovProduct_eq o ((g ^ m) • o) ((g⁻¹ ^ n) • o)
  have hdc := dist_comm ((g ^ m) • o) ((g⁻¹ ^ n) • o)
  linarith

/-- The attracting and repelling endpoints of a loxodromic element are distinct:
$g^\infty \ne g^{-\infty}$. -/
theorem IsLoxodromic.posFix_ne_negFix {g : G} (hg : IsLoxodromic X g) (o : X) :
    hg.posFix o ≠ hg.negFix o := by
  intro heq
  obtain ⟨H, _, hle⟩ := gromovProduct_pow_inv_pow_le hg o
  have hequiv : Metric.GromovSeqEquiv o
      (fun m : ℕ ↦ (g ^ m) • o) (fun n : ℕ ↦ (g⁻¹ ^ n) • o) :=
    (Metric.GromovBoundary.mk_eq_mk_iff _ _).mp heq
  obtain ⟨N, hN⟩ := hequiv (H + 1)
  linarith [hN N le_rfl N le_rfl, hle N N]

/-- The forward sequence $g^n \cdot o$ converges in `GromovCompactification o` to $g^\infty$. -/
theorem IsLoxodromic.tendsto_pow_smul {g : G} (hg : IsLoxodromic X g) (o : X) :
    Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl o ((g ^ n) • o)) atTop
      (𝓝 (Metric.GromovCompactification.inr o (hg.posFix o))) :=
  Metric.tendsto_inl_mk (hg.isGromovSeq_pow o)

/-- The backward sequence $g^{-n} \cdot o$ converges in `GromovCompactification o` to
$g^{-\infty}$. -/
theorem IsLoxodromic.tendsto_inv_pow_smul {g : G} (hg : IsLoxodromic X g) (o : X) :
    Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl o ((g⁻¹ ^ n) • o)) atTop
      (𝓝 (Metric.GromovCompactification.inr o (hg.negFix o))) :=
  hg.inv.tendsto_pow_smul o

/-- The attracting fixed point $g^\infty$ lies in the limit set `MulAction.limitSet G o`. -/
theorem IsLoxodromic.posFix_mem_limitSet {g : G} (hg : IsLoxodromic X g) (o : X) :
    hg.posFix o ∈ limitSet G o :=
  mem_limitSet_iff_exists_seq.mpr ⟨fun n ↦ g ^ n, hg.tendsto_pow_smul o⟩

/-- The repelling fixed point $g^{-\infty}$ lies in the limit set `MulAction.limitSet G o`. -/
theorem IsLoxodromic.negFix_mem_limitSet {g : G} (hg : IsLoxodromic X g) (o : X) :
    hg.negFix o ∈ limitSet G o :=
  hg.inv.posFix_mem_limitSet o

/-- A loxodromic element $g$ fixes its attracting endpoint $g^\infty$. -/
@[simp]
theorem IsLoxodromic.smul_posFix {g : G} (hg : IsLoxodromic X g) (o : X) :
    g • hg.posFix o = hg.posFix o := by
  rw [IsLoxodromic.posFix, smul_gromovBoundary_mk, Metric.GromovBoundary.mk_eq_mk_iff]
  intro M
  obtain ⟨N, hN⟩ := (hg.isGromovSeq_pow o) M
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have heq : g • ((g ^ m) • o) = (g ^ (m + 1)) • o := by rw [← mul_smul, pow_succ']
  change M ≤ Metric.gromovProduct o (g • ((g ^ m) • o)) ((g ^ n) • o)
  rw [heq]
  exact hN (m + 1) (by omega) n hn

/-- A loxodromic element $g$ fixes its repelling endpoint $g^{-\infty}$. -/
@[simp]
theorem IsLoxodromic.smul_negFix {g : G} (hg : IsLoxodromic X g) (o : X) :
    g • hg.negFix o = hg.negFix o := by
  rw [smul_eq_iff_eq_inv_smul]; exact (hg.inv.smul_posFix o).symm

/-- Natural-power invariance of attracting endpoints for $k \ge 1$. -/
theorem IsLoxodromic.posFix_pow {g : G} (hg : IsLoxodromic X g) (o : X) {k : ℕ} (hk : k ≠ 0) :
    (hg.zpow (Int.natCast_ne_zero.mpr hk)).posFix o = hg.posFix o := by
  rw [IsLoxodromic.posFix, IsLoxodromic.posFix, Metric.GromovBoundary.mk_eq_mk_iff]
  intro M
  obtain ⟨N, hN⟩ := (hg.isGromovSeq_pow o) M
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have heq : ((g ^ (k : ℤ)) ^ m) • o = (g ^ (k * m)) • o := by
    rw [zpow_natCast, ← pow_mul]
  change M ≤ Metric.gromovProduct o (((g ^ (k : ℤ)) ^ m) • o) ((g ^ n) • o)
  rw [heq]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  exact hN (k * m) (hm.trans (Nat.le_mul_of_pos_left m hk1)) n hn

/-- Integer-power invariance of attracting endpoints for $k > 0$. -/
theorem IsLoxodromic.posFix_zpow_of_pos {g : G} (hg : IsLoxodromic X g) (o : X) {k : ℤ}
    (hk : 0 < k) : (hg.zpow (ne_of_gt hk)).posFix o = hg.posFix o := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  exact hg.posFix_pow o (Int.natCast_ne_zero.mp (ne_of_gt hk))

/-- Integer-power reversal of attracting endpoints for $k < 0$. -/
theorem IsLoxodromic.posFix_zpow_of_neg {g : G} (hg : IsLoxodromic X g) (o : X) {k : ℤ}
    (hk : k < 0) : (hg.zpow (ne_of_lt hk)).posFix o = hg.negFix o := by
  obtain ⟨n, hnk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk.le)
  have hk_eq : k = -((n : ℤ)) := by omega
  have hn_pos : n ≠ 0 := by omega
  have h1 : (hg.zpow (ne_of_lt hk)).posFix o =
      ((IsLoxodromic.zpow hg.inv (Int.natCast_ne_zero.mpr hn_pos)).posFix o) := by
    have hpow : g ^ k = g⁻¹ ^ (n : ℤ) := by rw [hk_eq, zpow_neg, inv_zpow]
    simp only [IsLoxodromic.posFix, hpow]
  rw [h1, IsLoxodromic.posFix_pow hg.inv o hn_pos, hg.posFix_inv]

/-- Conjugation equivariance of the attracting endpoint:
$(h g h^{-1})^\infty = h \cdot g^\infty$. -/
theorem IsLoxodromic.posFix_conj {g : G} (hg : IsLoxodromic X g) (o : X) (h : G) :
    (hg.conj h).posFix o = h • hg.posFix o := by
  rw [IsLoxodromic.posFix, IsLoxodromic.posFix, smul_gromovBoundary_mk,
    Metric.GromovBoundary.mk_eq_mk_iff]
  intro M
  obtain ⟨N, hN⟩ := (hg.isGromovSeq_pow o) (M + dist o (h • o) + dist o (h⁻¹ • o))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have heq : ((h * g * h⁻¹) ^ m) • o = h • ((g ^ m) • (h⁻¹ • o)) := by
    rw [conj_pow, mul_smul, mul_smul]
  change M ≤ Metric.gromovProduct o (((h * g * h⁻¹) ^ m) • o) (h • ((g ^ n) • o))
  rw [heq]
  have h1 := gromovProduct_smul_ge o h ((g ^ m) • (h⁻¹ • o)) ((g ^ n) • o)
  have h2 := Metric.gromovProduct_sub_le_dist o
    ((g ^ m) • o) ((g ^ m) • (h⁻¹ • o)) ((g ^ n) • o)
  have hd : dist ((g ^ m) • o) ((g ^ m) • (h⁻¹ • o)) = dist o (h⁻¹ • o) :=
    dist_smul _ _ _
  rw [hd] at h2
  have h5 := hN m hm n hn
  linarith

/-- Conjugation equivariance of the repelling endpoint:
$(h g h^{-1})^{-\infty} = h \cdot g^{-\infty}$. -/
theorem IsLoxodromic.negFix_conj {g : G} (hg : IsLoxodromic X g) (o : X) (h : G) :
    (hg.conj h).negFix o = h • hg.negFix o := by
  have heq : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
  have h1 := hg.inv.posFix_conj o h
  simpa only [IsLoxodromic.negFix, heq] using h1

omit [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X] in
private lemma gromovProduct_smul_pow_ge {g : G} (o : X) (x : X) {m n : ℕ} (hmn : n ≤ m) :
    Metric.gromovProduct o ((g ^ n) • o) ((g ^ m) • o) -
        Metric.gromovProduct o x ((g⁻¹ ^ n) • o) ≤
      Metric.gromovProduct o ((g ^ n) • x) ((g ^ m) • o) := by
  have h1 : dist o ((g ^ n) • x) = dist ((g⁻¹ ^ n) • o) x := by
    rw [← dist_smul (g⁻¹ ^ n) o ((g ^ n) • x), inv_pow, ← mul_smul, inv_mul_cancel,
      one_smul]
  have h2 : dist ((g ^ n) • x) ((g ^ m) • o) = dist x ((g ^ (m - n)) • o) := by
    rw [← dist_smul (g ^ n)⁻¹ ((g ^ n) • x) ((g ^ m) • o), inv_smul_smul, ← mul_smul,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, neg_add_eq_sub,
      ← Int.ofNat_sub hmn, zpow_natCast]
  have h3 : dist o ((g⁻¹ ^ n) • o) = dist o ((g ^ n) • o) := by
    rw [inv_pow, ← dist_smul (g ^ n) o ((g ^ n)⁻¹ • o), smul_inv_smul, dist_comm]
  have h4 : dist ((g ^ n) • o) ((g ^ m) • o) = dist o ((g ^ (m - n)) • o) := by
    rw [← dist_smul (g ^ n)⁻¹ ((g ^ n) • o) ((g ^ m) • o), inv_smul_smul, ← mul_smul,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, neg_add_eq_sub,
      ← Int.ofNat_sub hmn, zpow_natCast]
  have hgp1 := Metric.gromovProduct_eq o x ((g⁻¹ ^ n) • o)
  have hgp2 := Metric.gromovProduct_eq o ((g ^ n) • o) ((g ^ m) • o)
  have hgp3 := Metric.gromovProduct_eq o ((g ^ n) • x) ((g ^ m) • o)
  have htri := dist_triangle x o ((g ^ (m - n)) • o)
  rw [dist_comm x o] at htri
  rw [dist_comm ((g⁻¹ ^ n) • o) x] at h1
  linarith

omit [TauCeti.IsGeodesicSpace X] in
private lemma eventually_gromovProduct_le_of_extGromovProduct_le
    {o x : X} {z : Metric.GromovCompactification o} {C : ℝ} (hC : 0 ≤ C) {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X)
    (hz : Metric.extGromovProduct o z (Metric.GromovCompactification.inl o x) ≤ ENNReal.ofReal C)
    {u : ℕ → X} (hu : Metric.GromovCompactification.IsRep o z u) :
    ∃ K : ℕ, ∀ k ≥ K, Metric.gromovProduct o (u k) x ≤ C + 2 * δ + 1 := by
  rcases z.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨ξ, rfl⟩
  · rw [Metric.GromovCompactification.isRep_inl_iff] at hu; subst hu
    rw [Metric.extGromovProduct_inl_inl] at hz
    refine ⟨0, fun _ _ ↦ ?_⟩
    by_contra! hgt
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ.nonneg])).mpr
      (by linarith [hδ.nonneg] : C < Metric.gromovProduct o y x)
    exact (lt_of_lt_of_le hlt hz).false
  · obtain ⟨hu', rfl⟩ := hu
    obtain ⟨K, hK⟩ := hu' (C + 2 * δ + 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra! hgt
    have hlow : ∀ k' ≥ K, C + δ + 1 ≤ Metric.gromovProduct o (u k') x := fun k' hk' ↦ by
      have h1 := hδ.le_gromovProduct o (u k') (u k) x
      have h2 := hK k' hk' k hk
      linarith [le_min h2 hgt.le]
    have hseq : ENNReal.ofReal (C + δ + 1) ≤
        Metric.seqPairLiminf o u (fun _ ↦ x) :=
      Metric.le_seqPairLiminf_of_exists
        ⟨K, fun m hm _ _ ↦ ENNReal.ofReal_le_ofReal (hlow m hm)⟩
    have hext := hseq.trans
      (Metric.seqPairLiminf_le_extGromovProduct
        ((Metric.GromovCompactification.isRep_inr_iff _ _).mpr ⟨hu', rfl⟩)
        (Metric.GromovCompactification.isRep_inl_iff x _ |>.mpr rfl))
    have hlt : ENNReal.ofReal C < ENNReal.ofReal (C + δ + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ.nonneg])).mpr (by linarith [hδ.nonneg])
    exact (lt_of_lt_of_le hlt (hext.trans hz)).false

/-- **North–South Contraction on $\overline{X}$**: for any loxodromic element $g$ and any
thresholds $r_+, r_- \in \mathbb{R}$, there exists $N \in \mathbb{N}$ such that for all $n \ge N$,
$g^n$ maps `GromovCompactification o \ gromovNbhd o (hg.negFix o) r_-` into
`gromovNbhd o (hg.posFix o) r_+`. -/
theorem IsLoxodromic.exists_forall_smul_mem_gromovNbhd {g : G} (hg : IsLoxodromic X g) (o : X)
    (rPos rNeg : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : Metric.GromovCompactification o,
      z ∉ Metric.gromovNbhd o (hg.negFix o) rNeg →
        (g ^ n) • z ∈ Metric.gromovNbhd o (hg.posFix o) rPos := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  let R₁ : ℝ := max rPos 0
  let R₂ : ℝ := max rNeg 0
  obtain ⟨N₁, hN₁⟩ := (hg.isGromovSeq_pow o) (R₁ + R₂ + 6 * δ + 4)
  obtain ⟨N₂, hN₂⟩ := (hg.inv.isGromovSeq_pow o) (R₂ + 4 * δ + 2)
  refine ⟨max N₁ N₂, fun n hn z hz ↦ ?_⟩
  rw [Metric.mem_gromovNbhd_iff, not_lt] at hz
  have hzn : Metric.extGromovProduct o z (Metric.GromovCompactification.inr o (hg.negFix o)) ≤
      ENNReal.ofReal R₂ := hz.trans (ENNReal.ofReal_le_ofReal (le_max_left rNeg 0))
  have hinl : ENNReal.ofReal (R₂ + 4 * δ + 2) ≤
      Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((g⁻¹ ^ n) • o))
        (Metric.GromovCompactification.inr o (hg.negFix o)) :=
    (Metric.le_seqPairLiminf_of_exists ⟨N₂, fun _ _ j hj ↦ ENNReal.ofReal_le_ofReal
      (hN₂ n ((le_max_right N₁ N₂).trans hn) j hj)⟩).trans
      (Metric.seqPairLiminf_le_extGromovProduct
        (Metric.GromovCompactification.isRep_inl_iff _ _ |>.mpr rfl)
        ((Metric.GromovCompactification.isRep_inr_iff _ _).mpr ⟨hg.inv.isGromovSeq_pow o, rfl⟩))
  have hzx : Metric.extGromovProduct o z
      (Metric.GromovCompactification.inl o ((g⁻¹ ^ n) • o)) ≤
        ENNReal.ofReal (R₂ + 2 * δ) := by
    by_contra! hgt
    have hlt2 : ENNReal.ofReal (R₂ + 2 * δ) <
        Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((g⁻¹ ^ n) • o))
          (Metric.GromovCompactification.inr o (hg.negFix o)) :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
        (by linarith [hδ.nonneg, le_max_right rNeg 0])).mpr (by linarith [hδ.nonneg])) hinl
    have hle := (Metric.min_extGromovProduct_le hδ o z
      (Metric.GromovCompactification.inl o ((g⁻¹ ^ n) • o))
      (Metric.GromovCompactification.inr o (hg.negFix o))).trans (add_le_add hzn le_rfl)
    rw [← ENNReal.ofReal_add (le_max_right rNeg 0) (by linarith [hδ.nonneg])] at hle
    exact (lt_of_lt_of_le (lt_min hgt hlt2) hle).false
  obtain ⟨u, hu⟩ : ∃ u : ℕ → X, Metric.GromovCompactification.IsRep o z u := by
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · exact ⟨fun _ ↦ x, rfl⟩
    · obtain ⟨u, hu', rfl⟩ := ξ.exists_rep; exact ⟨u, ⟨hu', rfl⟩⟩
  obtain ⟨K, hK⟩ := eventually_gromovProduct_le_of_extGromovProduct_le
    (by linarith [hδ.nonneg, le_max_right rNeg 0]) hδ hzx hu
  have hsmul_seq : ENNReal.ofReal (R₁ + 1) ≤
      Metric.seqPairLiminf o (fun k ↦ (g ^ n) • u k) (fun m ↦ (g ^ m) • o) := by
    refine Metric.le_seqPairLiminf_of_exists ⟨max K (max n N₁), fun k hk m hm ↦ ?_⟩
    have hK' := hK k ((le_max_left _ _).trans hk)
    have hgp := hN₁ n ((le_max_left N₁ N₂).trans hn) m
      ((le_max_right n N₁).trans ((le_max_right K _).trans hm))
    dsimp only at hgp
    have hge := gromovProduct_smul_pow_ge (g := g) o (u k)
      ((le_max_left n N₁).trans ((le_max_right K _).trans hm))
    exact ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])
  have hfin := hsmul_seq.trans (Metric.seqPairLiminf_le_extGromovProduct
    (isRep_smul (g ^ n) hu)
    ((Metric.GromovCompactification.isRep_inr_iff _ _).mpr ⟨hg.isGromovSeq_pow o, rfl⟩))
  rw [Metric.mem_gromovNbhd_iff]
  have hposR : 0 < R₁ + 1 := by dsimp only [R₁]; linarith [le_max_right rPos 0]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hposR).mpr
    (lt_of_le_of_lt (le_max_left rPos 0) (lt_add_one R₁))) hfin

/-- **North–South Contraction for Open Neighborhoods**: for any open sets
$U, V \subseteq \overline{X}$ with $g^\infty \in U$ and $g^{-\infty} \in V$, all sufficiently
large powers $g^n$ map $\overline{X} \setminus V$ into $U$. -/
theorem IsLoxodromic.exists_forall_smul_mem_open {g : G} (hg : IsLoxodromic X g) (o : X)
    {U V : Set (Metric.GromovCompactification o)} (hU : IsOpen U) (hV : IsOpen V)
    (hpos : Metric.GromovCompactification.inr o (hg.posFix o) ∈ U)
    (hneg : Metric.GromovCompactification.inr o (hg.negFix o) ∈ V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : Metric.GromovCompactification o,
      z ∉ V → (g ^ n) • z ∈ U := by
  obtain ⟨rPos, hrPos⟩ := Metric.mem_nhds_inr_iff.mp (hU.mem_nhds hpos)
  obtain ⟨rNeg, hrNeg⟩ := Metric.mem_nhds_inr_iff.mp (hV.mem_nhds hneg)
  obtain ⟨N, hN⟩ := hg.exists_forall_smul_mem_gromovNbhd o rPos rNeg
  exact ⟨N, fun n hn z hzV ↦ hrPos (hN n hn z fun hzNb ↦ hzV (hrNeg hzNb))⟩

/-- The boundary fixed-point set of a loxodromic element $g$ consists solely of its attracting and
repelling endpoints: $\mathrm{Fix}_\partial(g) = \{g^\infty, g^{-\infty}\}$. -/
theorem IsLoxodromic.boundaryFixSet_eq_pair {g : G} (hg : IsLoxodromic X g) (o : X) :
    boundaryFixSet o g = {hg.posFix o, hg.negFix o} := by
  ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have hfinPos : Metric.boundaryGromovProduct o p (hg.posFix o) ≠ ⊤ :=
      fun ht ↦ hne.1 ((Metric.boundaryGromovProduct_eq_top_iff o p (hg.posFix o)).mp ht)
    have hfinNeg : Metric.boundaryGromovProduct o p (hg.negFix o) ≠ ⊤ :=
      fun ht ↦ hne.2 ((Metric.boundaryGromovProduct_eq_top_iff o p (hg.negFix o)).mp ht)
    let rPos : ℝ := (Metric.boundaryGromovProduct o p (hg.posFix o)).toReal + 1
    let rNeg : ℝ := (Metric.boundaryGromovProduct o p (hg.negFix o)).toReal + 1
    have hpNotNeg : Metric.GromovCompactification.inr o p ∉
        Metric.gromovNbhd o (hg.negFix o) rNeg := by
      rw [Metric.mem_gromovNbhd_iff, Metric.extGromovProduct_inr_inr, not_lt,
        ← ENNReal.ofReal_toReal hfinNeg]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    obtain ⟨N, hN⟩ := hg.exists_forall_smul_mem_gromovNbhd o rPos rNeg
    have hpFixN : (g ^ N) • p = p := by
      simpa only [mem_boundaryFixSet_iff, zpow_natCast] using
        boundaryFixSet_subset_boundaryFixSet_zpow o g (N : ℤ) hp
    have hmem := hN N le_rfl (Metric.GromovCompactification.inr o p) hpNotNeg
    rw [smul_inr, hpFixN, Metric.mem_gromovNbhd_iff, Metric.extGromovProduct_inr_inr] at hmem
    have hle : Metric.boundaryGromovProduct o p (hg.posFix o) ≤ ENNReal.ofReal rPos := by
      rw [← ENNReal.ofReal_toReal hfinPos]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    exact (lt_of_lt_of_le hmem hle).false
  · rcases hp with rfl | rfl
    · exact hg.smul_posFix o
    · exact hg.smul_negFix o

/-- Integer-power invariance of repelling endpoints for $k > 0$. -/
theorem IsLoxodromic.negFix_zpow_of_pos {g : G} (hg : IsLoxodromic X g) (o : X) {k : ℤ}
    (hk : 0 < k) : (hg.zpow (ne_of_gt hk)).negFix o = hg.negFix o := by
  have h1 : (hg.zpow (ne_of_gt hk)).negFix o =
      (IsLoxodromic.zpow hg.inv (ne_of_gt hk)).posFix o := by
    simp only [IsLoxodromic.negFix, IsLoxodromic.posFix, inv_zpow]
  rw [h1, IsLoxodromic.posFix_zpow_of_pos hg.inv o hk, hg.posFix_inv]

/-- Integer-power reversal of repelling endpoints for $k < 0$. -/
theorem IsLoxodromic.negFix_zpow_of_neg {g : G} (hg : IsLoxodromic X g) (o : X) {k : ℤ}
    (hk : k < 0) : (hg.zpow (ne_of_lt hk)).negFix o = hg.posFix o := by
  have h1 : (hg.zpow (ne_of_lt hk)).negFix o =
      (IsLoxodromic.zpow hg.inv (ne_of_lt hk)).posFix o := by
    simp only [IsLoxodromic.negFix, IsLoxodromic.posFix, inv_zpow]
  rw [h1, IsLoxodromic.posFix_zpow_of_neg hg.inv o hk, hg.negFix_inv]

/-- For a loxodromic element $g$ and any nonzero $k \in \mathbb{Z}$, $\mathrm{Fix}_\partial(g^k) =
\mathrm{Fix}_\partial(g)$. -/
theorem boundaryFixSet_zpow_of_ne_zero {g : G} (hg : IsLoxodromic X g) (o : X) {k : ℤ}
    (hk : k ≠ 0) : boundaryFixSet o (g ^ k) = boundaryFixSet o g := by
  rw [(hg.zpow hk).boundaryFixSet_eq_pair o, hg.boundaryFixSet_eq_pair o]
  rcases lt_trichotomy k 0 with hk' | rfl | hk'
  · rw [IsLoxodromic.posFix_zpow_of_neg hg o hk', IsLoxodromic.negFix_zpow_of_neg hg o hk',
      Set.pair_comm]
  · exact absurd rfl hk
  · rw [IsLoxodromic.posFix_zpow_of_pos hg o hk', IsLoxodromic.negFix_zpow_of_pos hg o hk']

/-- **Loxodromic Product Lemma**: if $g$ is loxodromic and $h \in G$ satisfies
$h \cdot g^\infty \ne g^{-\infty}$, then $h g^n$ is loxodromic for all sufficiently large
$n \in \mathbb{N}$. -/
theorem IsLoxodromic.exists_isLoxodromic_mul_pow {g : G} (hg : IsLoxodromic X g) (o : X)
    {h : G} (hne : h • hg.posFix o ≠ hg.negFix o) :
    ∃ N : ℕ, ∀ n ≥ N, IsLoxodromic X (h * g ^ n) := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hfin : Metric.boundaryGromovProduct o (h • hg.posFix o) (hg.negFix o) ≠ ⊤ :=
    fun ht ↦ hne ((Metric.boundaryGromovProduct_eq_top_iff o _ _).mp ht)
  let r : ℝ :=
    (Metric.boundaryGromovProduct o (h • hg.posFix o) (hg.negFix o)).toReal + 2 * δ + 1
  let C : ℝ := r + 4 * δ + 1
  have hr_nn : 0 ≤ r := by
    dsimp only [r]; linarith [ENNReal.toReal_nonneg (a :=
      Metric.boundaryGromovProduct o (h • hg.posFix o) (hg.negFix o)), hδ.nonneg]
  have hC_pos : 0 < C := by dsimp only [C]; linarith [hδ.nonneg]
  have hdisj : Disjoint (Metric.gromovNbhd o (h • hg.posFix o) r)
      (Metric.gromovNbhd o (hg.negFix o) r) := by
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    have htri := Metric.min_extGromovProduct_le hδ o
      (Metric.GromovCompactification.inr o (h • hg.posFix o)) z
      (Metric.GromovCompactification.inr o (hg.negFix o))
    rw [Metric.extGromovProduct_inr_inr] at htri
    rw [Metric.mem_gromovNbhd_iff] at hz₁ hz₂; rw [Metric.extGromovProduct_comm] at hz₁
    have hle : Metric.boundaryGromovProduct o (h • hg.posFix o) (hg.negFix o) +
        ENNReal.ofReal (2 * δ) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
        (by linarith [hδ.nonneg])]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [r]; linarith)
    exact (lt_of_lt_of_le (lt_min hz₁ hz₂) (htri.trans hle)).false
  have htendPos : Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl o ((h * g ^ n) • o))
      atTop (𝓝 (Metric.GromovCompactification.inr o (h • hg.posFix o))) := by
    have hcont := ((gromovCompactificationHomeomorph o h).continuous.tendsto _).comp
      (hg.tendsto_pow_smul o)
    simpa only [Function.comp_def, gromovCompactificationHomeomorph_apply, smul_inl, smul_inr,
      ← mul_smul] using hcont
  have htendNeg :
      Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl o ((h * g ^ n)⁻¹ • o))
        atTop (𝓝 (Metric.GromovCompactification.inr o (hg.negFix o))) := by
    rw [Metric.tendsto_inr_iff]
    refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun B ↦ ?_
    let dNN : NNReal := ⟨dist o (h⁻¹ • o), dist_nonneg⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (Metric.tendsto_inr_iff.mp
        (hg.inv.tendsto_pow_smul o))) (B + dNN))
    refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    have heq : (h * g ^ n)⁻¹ • o = (g⁻¹ ^ n) • (h⁻¹ • o) := by
      rw [mul_inv_rev, inv_pow, mul_smul]
    have hle := Metric.extGromovProduct_inl_le_add_dist o ((g⁻¹ ^ n) • o)
      ((g⁻¹ ^ n) • (h⁻¹ • o)) (Metric.GromovCompactification.inr o (hg.negFix o))
    rw [dist_smul, ← heq] at hle
    have hlt : (B : ℝ≥0∞) + ENNReal.ofReal (dist o (h⁻¹ • o)) <
        Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((g⁻¹ ^ n) • o))
          (Metric.GromovCompactification.inr o (hg.negFix o)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ← ENNReal.coe_add]; exact hN₁ n hn
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp (lt_of_lt_of_le hlt hle)
  have hτ := hg.stableTranslationLength_pos o
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge
    ((2 * C + 4 * δ + dist o (h • o) + 1) / stableTranslationLength o g)
  have hmemPos : ∀ᶠ n in atTop, Metric.GromovCompactification.inl o ((h * g ^ n) • o) ∈
      Metric.gromovNbhd o (h • hg.posFix o) C :=
    htendPos (Metric.gromovNbhd_mem_nhds o (h • hg.posFix o) C)
  have hmemNeg : ∀ᶠ n in atTop, Metric.GromovCompactification.inl o ((h * g ^ n)⁻¹ • o) ∈
      Metric.gromovNbhd o (hg.negFix o) r :=
    htendNeg (Metric.gromovNbhd_mem_nhds o (hg.negFix o) r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmemPos.and (hmemNeg.and (eventually_ge_atTop N₂)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hposN, hnegN, hn2⟩ := hN n hn
  have hgp_le : Metric.gromovProduct o ((h * g ^ n) • o) ((h * g ^ n)⁻¹ • o) ≤ C := by
    by_contra! hgt
    have h1 : ENNReal.ofReal C ≤ Metric.extGromovProduct o
        (Metric.GromovCompactification.inl o ((h * g ^ n) • o))
        (Metric.GromovCompactification.inl o ((h * g ^ n)⁻¹ • o)) := by
      rw [Metric.extGromovProduct_inl_inl]; exact ENNReal.ofReal_le_ofReal hgt.le
    rw [Metric.mem_gromovNbhd_iff, Metric.extGromovProduct_comm] at hposN
    have hmin : ENNReal.ofReal (r + 2 * δ) + ENNReal.ofReal (2 * δ) <
        min (Metric.extGromovProduct o (Metric.GromovCompactification.inr o (h • hg.posFix o))
              (Metric.GromovCompactification.inl o ((h * g ^ n) • o)))
            (Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((h * g ^ n) • o))
              (Metric.GromovCompactification.inl o ((h * g ^ n)⁻¹ • o))) := by
      refine lt_min ?_ ?_
      · refine lt_of_le_of_lt ?_ hposN
        rw [← ENNReal.ofReal_add (by linarith [hδ.nonneg]) (by linarith [hδ.nonneg])]
        exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)
      · refine lt_of_lt_of_le ?_ h1
        rw [← ENNReal.ofReal_add (by linarith [hδ.nonneg]) (by linarith [hδ.nonneg])]
        exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp only [C]; linarith)
    have hbad := (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp (lt_of_lt_of_le hmin
      (Metric.min_extGromovProduct_le hδ o
        (Metric.GromovCompactification.inr o (h • hg.posFix o))
        (Metric.GromovCompactification.inl o ((h * g ^ n) • o))
        (Metric.GromovCompactification.inl o ((h * g ^ n)⁻¹ • o))))
    rw [Metric.extGromovProduct_comm, ← Metric.mem_gromovNbhd_iff] at hbad
    exact Set.disjoint_left.mp hdisj
      (Metric.gromovNbhd_anti _ (by linarith [hδ.nonneg]) hbad) hnegN
  have hdist_fn : 2 * C + 4 * δ + 1 ≤ dist o ((h * g ^ n) • o) := by
    have htri := dist_triangle (h • o) o ((h * g ^ n) • o)
    have hd : dist (h • o) ((h * g ^ n) • o) = dist o ((g ^ n) • o) := by
      rw [mul_smul, dist_smul]
    have hn_le := (div_le_iff₀ hτ).mp (hN₂.trans (Nat.cast_le.mpr hn2))
    rw [dist_comm (h • o) o] at htri
    linarith [mul_stableTranslationLength_le_dist_pow o g n]
  have hdist_sq : dist o (((h * g ^ n) ^ 2) • o) = 2 * dist o ((h * g ^ n) • o) -
      2 * Metric.gromovProduct o ((h * g ^ n) • o) ((h * g ^ n)⁻¹ • o) := by
    have hd1 : dist o (((h * g ^ n) ^ 2) • o) =
        dist ((h * g ^ n) • o) ((h * g ^ n)⁻¹ • o) := by
      rw [sq, mul_smul, ← dist_smul (h * g ^ n)⁻¹ o _, inv_smul_smul, dist_comm]
    have hd2 : dist o ((h * g ^ n)⁻¹ • o) = dist o ((h * g ^ n) • o) := by
      rw [← dist_smul (h * g ^ n) o _, smul_inv_smul, dist_comm]
    rw [hd1, Metric.gromovProduct_eq, hd2]; ring
  exact isLoxodromic_of_dist_sq_gt hδ o (h * g ^ n) (by linarith)

end LoxodromicEndpoints

end MulAction
