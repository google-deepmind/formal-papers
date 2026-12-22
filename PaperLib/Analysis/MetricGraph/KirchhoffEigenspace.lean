module

public import PaperLib.Analysis.MetricGraph.Equilateral
public import PaperLib.Analysis.MetricGraph.SchrodingerDomain

/-!
# Strong Kirchhoff Eigenspaces and Spectral Equality Criterion on Compact Metric Graphs

Develops the strong $W^{2,2}$ Kirchhoff Laplacian eigenspaces $\mathcal{E}_\mu(\Gamma) =
\ker(\mathcal{L}(0) - \mu I)$ on compact rayless metric multigraphs $\Gamma$, proving their linear
isomorphism with variational $H^1(\Gamma)$ eigenspaces, triviality for $\mu < 0$,
finite-dimensionality, exact eigenvalue multiplicity
`Module.finrank ℝ (Γ.kirchhoffEigenspace μ) = { k : ℕ | Γ.schrodingerEigval ∅ 0 0 k = μ }.ncard`,
one-dimensionality at `μ = 0` on connected graphs, characterization of Kirchhoff isospectrality
via pointwise eigenspace dimension equality, and the `K₂` vs `segmentGraph 1` spectral witness.

## Main declarations

- `MetricGraph.OperatorDomain.schrodingerAction_add`,
  `MetricGraph.OperatorDomain.schrodingerAction_smul`,
  `MetricGraph.OperatorDomain.schrodingerActionₗ`, `MetricGraph.kirchhoffEigenspace`,
  `MetricGraph.weakKirchhoffEigenspace`, `MetricGraph.kirchhoffEigenspace_iff_weakEigenspace`,
  `MetricGraph.kirchhoffEigenspaceLinearEquiv`, `MetricGraph.kirchhoffEigenspace_eq_bot_of_neg`,
  `MetricGraph.finite_setOf_schrodingerEigval_eq`,
  `MetricGraph.finiteDimensional_kirchhoffEigenspace`,
  `MetricGraph.finrank_kirchhoffEigenspace_eq_ncard_schrodingerEigval`,
  `MetricGraph.finrank_kirchhoffEigenspace_zero_of_isConnected`,
  `MetricGraph.schrodingerEigval_eq_iff_forall_finrank_kirchhoffEigenspace_eq`,
  `MetricGraph.exists_completeTwo_equilateral_kirchhoff_witness`

## References

* John Stewart Fabila-Carrasco, Fernando Lledó, Olaf Post, *Isospectral graphs via spectral
  bracketing*, arXiv:2207.03924 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace MetricGraph

section KirchhoffEigenspace

private lemma eq_of_forall_inner_toL2_eq {V BEdge : Type*} [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {f g : G.GraphL2}
    (h : ∀ w : G.FormDomain D, ⟪f, FormDomain.toL2 w⟫_ℝ = ⟪g, FormDomain.toL2 w⟫_ℝ) :
    f = g := by
  have hdense : DenseRange (FormDomain.toL2 (G := G) (D := D)) := FormDomain.denseRange_toL2
  have hsub : range (FormDomain.toL2 (G := G) (D := D)) ⊆
      {y : G.GraphL2 | ⟪f, y⟫_ℝ = ⟪g, y⟫_ℝ} := by rintro _ ⟨w, rfl⟩; exact h w
  have hclosed : IsClosed {y : G.GraphL2 | ⟪f, y⟫_ℝ = ⟪g, y⟫_ℝ} :=
    isClosed_eq (innerSL ℝ (E := G.GraphL2) f).continuous
      (innerSL ℝ (E := G.GraphL2) g).continuous
  have hfg := (hclosed.closure_subset_iff.mpr hsub) (hdense.closure_eq ▸ mem_univ (f - g))
  rw [Set.mem_ofPred_eq] at hfg
  exact sub_eq_zero.mp ((@inner_self_eq_zero ℝ G.GraphL2 _ _ _ (f - g)).mp
    (by rw [inner_sub_left, hfg, sub_self]))

/-- Additivity of `OperatorDomain.schrodingerAction q`. -/
theorem OperatorDomain.schrodingerAction_add {V BEdge : Type*} [Finite V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} (q : G.GraphL2)
    (U₁ U₂ : G.OperatorDomain D α) :
    OperatorDomain.schrodingerAction q (U₁ + U₂) =
      OperatorDomain.schrodingerAction q U₁ + OperatorDomain.schrodingerAction q U₂ :=
  eq_of_forall_inner_toL2_eq (D := D) fun w ↦ by
    rw [← OperatorDomain.schrodingerForm_eq_inner q (U₁ + U₂) w, map_add, map_add,
      add_apply, OperatorDomain.schrodingerForm_eq_inner q U₁ w,
      OperatorDomain.schrodingerForm_eq_inner q U₂ w, inner_add_left]

/-- Scalar homogeneity of `OperatorDomain.schrodingerAction q`. -/
theorem OperatorDomain.schrodingerAction_smul {V BEdge : Type*} [Finite V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} (q : G.GraphL2) (c : ℝ)
    (U : G.OperatorDomain D α) :
    OperatorDomain.schrodingerAction q (c • U) = c • OperatorDomain.schrodingerAction q U :=
  eq_of_forall_inner_toL2_eq (D := D) fun w ↦ by
    rw [← OperatorDomain.schrodingerForm_eq_inner q (c • U) w, map_smul, map_smul,
      smul_apply, smul_eq_mul, OperatorDomain.schrodingerForm_eq_inner q U w,
      real_inner_smul_left]

/-- Bundled $\mathbb{R}$-linear strong Schrödinger action
$\mathcal{L}(q) : \mathcal{D}_0(\Gamma) \to L^2(\Gamma; \mathbb{R})$. -/
noncomputable def OperatorDomain.schrodingerActionₗ {V BEdge : Type*} [Finite V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} (q : G.GraphL2) :
    G.OperatorDomain D α →ₗ[ℝ] G.GraphL2 where
  toFun := OperatorDomain.schrodingerAction q
  map_add' := OperatorDomain.schrodingerAction_add q
  map_smul' := OperatorDomain.schrodingerAction_smul q

@[simp, grind =] lemma OperatorDomain.schrodingerActionₗ_apply {V BEdge : Type*} [Finite V]
    [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} (q : G.GraphL2)
    (U : G.OperatorDomain D α) :
    OperatorDomain.schrodingerActionₗ q U = OperatorDomain.schrodingerAction q U := rfl

private lemma sum_integral_zero_graphL2_mul {V BEdge : Type*} [Fintype BEdge]
    (Γ : MetricGraph V BEdge Empty) (u w : Γ.FormDomain ∅) :
    (∑ e : BEdge, ∫ x in Ioo 0 (Γ.edgeLen e),
      (0 : Γ.GraphL2) e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) = 0 :=
  Finset.sum_eq_zero fun e _ ↦ by
    have hae : (fun x ↦ (0 : Γ.GraphL2) e x * FormDomain.edgeRep u e x *
        FormDomain.edgeRep w e x) =ᵐ[volume.restrict (Ioo 0 (Γ.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (Γ.edgeLen e)))] with x hx
      rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hae, integral_zero]

section BasicKirchhoff

variable {V BEdge : Type*} [Finite V] [Fintype BEdge] (Γ : MetricGraph V BEdge Empty)

/-- Strong Kirchhoff eigenspace `ker (L(0) - μ I) ≤ OperatorDomain ∅ 0` at `μ : ℝ`. -/
noncomputable def kirchhoffEigenspace (μ : ℝ) : Submodule ℝ (Γ.OperatorDomain ∅ 0) :=
  LinearMap.ker (OperatorDomain.schrodingerActionₗ (G := Γ) (D := ∅) (α := 0) 0 -
    μ • (OperatorDomain.toL2 (G := Γ) (D := ∅) (α := 0)).toLinearMap)

lemma kirchhoffEigenspace_def (μ : ℝ) :
    Γ.kirchhoffEigenspace μ =
      LinearMap.ker (OperatorDomain.schrodingerActionₗ (G := Γ) (D := ∅) (α := 0) 0 -
        μ • (OperatorDomain.toL2 (G := Γ) (D := ∅) (α := 0)).toLinearMap) := rfl

/-- Membership characterization of `Γ.kirchhoffEigenspace μ`. -/
@[simp, grind =] theorem mem_kirchhoffEigenspace_iff {μ : ℝ} {U : Γ.OperatorDomain ∅ 0} :
    U ∈ Γ.kirchhoffEigenspace μ ↔
      OperatorDomain.schrodingerAction 0 U = μ • OperatorDomain.toL2 U := by
  simp [kirchhoffEigenspace_def, sub_eq_zero]

/-- Variational (weak) Kirchhoff eigenspace in `Γ.FormDomain ∅` at `μ : ℝ`. -/
noncomputable def weakKirchhoffEigenspace (μ : ℝ) : Submodule ℝ (Γ.FormDomain ∅) where
  carrier := { u | ∀ w : Γ.FormDomain ∅,
    Γ.schrodingerForm ∅ 0 0 u w = μ * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ }
  add_mem' hu₁ hu₂ w := by
    rw [map_add, add_apply, hu₁ w, hu₂ w, map_add, inner_add_left, mul_add]
  zero_mem' w := by
    rw [(Γ.schrodingerForm ∅ 0 0).map_zero, zero_apply, map_zero, inner_zero_left, mul_zero]
  smul_mem' c u hu w := by
    rw [map_smul, smul_apply, smul_eq_mul, hu w, map_smul, real_inner_smul_left]; ring

@[simp, grind =] theorem mem_weakKirchhoffEigenspace_iff {μ : ℝ} {u : Γ.FormDomain ∅} :
    u ∈ Γ.weakKirchhoffEigenspace μ ↔
      ∀ w : Γ.FormDomain ∅,
        Γ.schrodingerForm ∅ 0 0 u w = μ * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ := Iff.rfl

/-- Strong-to-weak Kirchhoff eigenspace equivalence. -/
theorem kirchhoffEigenspace_iff_weakEigenspace {μ : ℝ} {U : Γ.OperatorDomain ∅ 0} :
    U ∈ Γ.kirchhoffEigenspace μ ↔
      ∀ w : Γ.FormDomain ∅,
        Γ.schrodingerForm ∅ 0 0 (OperatorDomain.toFormDomain U) w =
          μ * ⟪FormDomain.toL2 (OperatorDomain.toFormDomain U), FormDomain.toL2 w⟫_ℝ := by
  rw [Γ.mem_kirchhoffEigenspace_iff]
  refine ⟨fun hU w ↦ ?_, fun hweak ↦ eq_of_forall_inner_toL2_eq (D := ∅) fun w ↦ ?_⟩
  · rw [OperatorDomain.schrodingerForm_eq_inner 0 U w, hU, OperatorDomain.toL2_eq,
      real_inner_smul_left]
  · rw [← OperatorDomain.schrodingerForm_eq_inner 0 U w, hweak w, OperatorDomain.toL2_eq,
      real_inner_smul_left]

/-- Linear isomorphism between the strong and variational Kirchhoff eigenspaces. -/
noncomputable def kirchhoffEigenspaceLinearEquiv (μ : ℝ) :
    Γ.kirchhoffEigenspace μ ≃ₗ[ℝ] Γ.weakKirchhoffEigenspace μ :=
  LinearEquiv.ofBijective
    ((OperatorDomain.toFormDomain (G := Γ) (D := ∅) (α := 0)).toLinearMap.restrict
      fun U hU ↦ (Γ.mem_weakKirchhoffEigenspace_iff).mpr
        ((Γ.kirchhoffEigenspace_iff_weakEigenspace).mp hU))
    ⟨fun _ _ h ↦ Subtype.ext (OperatorDomain.injective_toFormDomain (congrArg Subtype.val h)),
     fun ⟨u, hu⟩ ↦ by
       obtain ⟨U, ⟨hUf, hUa, _⟩, _⟩ :=
         Γ.existsUnique_operatorDomain_of_isWeakEigenfunction ∅ 0 0 μ
           ((Γ.mem_weakKirchhoffEigenspace_iff).mp hu)
       exact ⟨⟨U, (Γ.mem_kirchhoffEigenspace_iff).mpr (by rw [OperatorDomain.toL2_eq, hUf, hUa])⟩,
         Subtype.ext hUf⟩⟩

@[simp, grind =] lemma kirchhoffEigenspaceLinearEquiv_apply (μ : ℝ) (U : Γ.kirchhoffEigenspace μ) :
    (Γ.kirchhoffEigenspaceLinearEquiv μ U).val = OperatorDomain.toFormDomain U.val := rfl

private lemma schrodingerForm_kirchhoff_self (u : Γ.FormDomain ∅) :
    Γ.schrodingerForm ∅ 0 0 u u = ‖FormDomain.toDerivL2 u‖ ^ 2 := by
  classical let _ := Fintype.ofFinite V
  rw [Γ.schrodingerForm_apply ∅ 0 0 u u, real_inner_self_eq_norm_sq,
    sum_integral_zero_graphL2_mul Γ u u]
  simp

/-- Nonnegativity of the Kirchhoff Laplacian: `μ < 0 → Γ.kirchhoffEigenspace μ = ⊥`. -/
theorem kirchhoffEigenspace_eq_bot_of_neg {μ : ℝ} (hμ : μ < 0) :
    Γ.kirchhoffEigenspace μ = ⊥ := by
  rw [eq_bot_iff]; intro U hU; rw [Submodule.mem_bot]
  let u := OperatorDomain.toFormDomain U
  have hweak := (Γ.kirchhoffEigenspace_iff_weakEigenspace.mp hU) u
  rw [schrodingerForm_kirchhoff_self Γ u, real_inner_self_eq_norm_sq] at hweak
  by_contra hU0
  have hu0 : u ≠ 0 :=
    fun h0 ↦ hU0 (OperatorDomain.injective_toFormDomain (h0.trans (map_zero _).symm))
  have hneg : μ * ‖FormDomain.toL2 u‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hμ (norm_toL2_sq_pos hu0)
  linarith [sq_nonneg ‖FormDomain.toDerivL2 u‖]

/-- Every Kirchhoff eigenvalue level set `{ k : ℕ | Γ.schrodingerEigval ∅ 0 0 k = μ }` is finite. -/
theorem finite_setOf_schrodingerEigval_eq [Nonempty BEdge] (μ : ℝ) :
    { k : ℕ | Γ.schrodingerEigval ∅ 0 0 k = μ }.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (Γ.tendsto_schrodingerEigval_atTop ∅ 0 0)) (μ + 1))
  exact (finite_Iio N).subset fun k hk ↦ by
    by_contra hge; have hle := hN k (not_lt.mp hge); rw [Set.mem_ofPred_eq] at hk; linarith

private lemma nonempty_linearEquiv_weakKirchhoffEigenspace [Nonempty BEdge] (μ : ℝ) :
    Nonempty (Γ.weakKirchhoffEigenspace μ ≃ₗ[ℝ]
      ((Γ.finite_setOf_schrodingerEigval_eq μ).toFinset → ℝ)) := by
  obtain ⟨basis, eigvec, -, -, hJ_eq, heig⟩ := Γ.exists_schrodinger_eigenbasis ∅ 0 0
  let F := (Γ.finite_setOf_schrodingerEigval_eq μ).toFinset
  have heig_mem (k : F) : eigvec k.val ∈ Γ.weakKirchhoffEigenspace μ :=
    ((Γ.finite_setOf_schrodingerEigval_eq μ).mem_toFinset.mp k.property) ▸ fun w ↦ heig k.val w
  have horth_out (u : Γ.weakKirchhoffEigenspace μ) {k : ℕ} (hk : k ∉ F) :
      basis.repr (FormDomain.toL2 u.val) k = 0 := by
    have hne : Γ.schrodingerEigval ∅ 0 0 k ≠ μ :=
      mt (Γ.finite_setOf_schrodingerEigval_eq μ).mem_toFinset.mpr hk
    have h1 := ((Γ.mem_weakKirchhoffEigenspace_iff).mp u.property) (eigvec k)
    have h2 := heig k u.val
    rw [hJ_eq k, real_inner_comm] at h1
    rw [Γ.schrodingerForm_symm ∅ 0 0 (eigvec k) u.val, h1, hJ_eq k] at h2
    have hzero : (μ - Γ.schrodingerEigval ∅ 0 0 k) * ⟪basis k, FormDomain.toL2 u.val⟫_ℝ = 0 := by
      linarith
    rw [basis.repr_apply_apply]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne.symm)
  exact
    ⟨{ toFun := fun u k ↦ basis.repr (FormDomain.toL2 u.val) k.val
       map_add' := fun _ _ ↦ by ext _; simp
       map_smul' := fun _ _ ↦ by ext _; simp
       invFun := fun c ↦ ⟨∑ k : F, c k • eigvec k.val,
         Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k) (heig_mem k)⟩
       left_inv := fun u ↦ Subtype.ext <| FormDomain.injective_toL2 <| by
         have hfin_sum : ∑ k ∈ F, basis.repr (FormDomain.toL2 u.val) k • basis k =
             FormDomain.toL2 u.val :=
           (tsum_eq_sum fun k hk ↦ by simp [horth_out u hk]).symm.trans
             (basis.hasSum_repr (FormDomain.toL2 u.val)).tsum_eq
         change FormDomain.toL2 (∑ k : F, basis.repr
             (FormDomain.toL2 u.val) k.val • eigvec k.val) = _
         rw [map_sum]; simp_rw [map_smul, hJ_eq]
         exact (Finset.sum_attach F (fun k ↦ basis.repr (FormDomain.toL2 u.val) k • basis k)).trans
           hfin_sum
       right_inv := fun c ↦ by
         ext k; dsimp only; rw [basis.repr_apply_apply]
         change ⟪basis k.val, FormDomain.toL2 (∑ j : F, c j • eigvec j.val)⟫_ℝ = c k
         rw [map_sum]; simp_rw [map_smul, hJ_eq, inner_sum, real_inner_smul_right,
           orthonormal_iff_ite.mp basis.orthonormal]
         rw [Finset.sum_eq_single k]
         · simp
         · intro j _ hjk; simp [hjk.symm]
         · exact fun hm ↦ (hm (Finset.mem_univ k)).elim }⟩

/-- Every strong Kirchhoff eigenspace `Γ.kirchhoffEigenspace μ` is finite-dimensional. -/
theorem finiteDimensional_kirchhoffEigenspace (μ : ℝ) :
    FiniteDimensional ℝ (Γ.kirchhoffEigenspace μ) := by
  by_cases hne : Nonempty BEdge
  · obtain ⟨eqv⟩ := Γ.nonempty_linearEquiv_weakKirchhoffEigenspace μ
    exact LinearEquiv.finiteDimensional ((Γ.kirchhoffEigenspaceLinearEquiv μ).trans eqv).symm
  · rw [not_nonempty_iff] at hne
    have : Subsingleton (Γ.OperatorDomain ∅ 0) :=
      ⟨fun _ _ ↦ Subtype.ext (PiLp.ext fun e ↦ hne.false e |>.elim)⟩
    exact inferInstance

/-- Typeclass instance registering finite-dimensionality of `Γ.kirchhoffEigenspace μ`. -/
instance instFiniteDimensionalKirchhoffEigenspace (μ : ℝ) :
    FiniteDimensional ℝ (Γ.kirchhoffEigenspace μ) :=
  Γ.finiteDimensional_kirchhoffEigenspace μ

/-- Exact Kirchhoff eigenspace multiplicity formula. -/
theorem finrank_kirchhoffEigenspace_eq_ncard_schrodingerEigval [Nonempty BEdge] (μ : ℝ) :
    Module.finrank ℝ (Γ.kirchhoffEigenspace μ) =
      { k : ℕ | Γ.schrodingerEigval ∅ 0 0 k = μ }.ncard := by
  obtain ⟨eqv⟩ := Γ.nonempty_linearEquiv_weakKirchhoffEigenspace μ
  rw [((Γ.kirchhoffEigenspaceLinearEquiv μ).trans eqv).finrank_eq, Module.finrank_pi,
    Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ (Γ.finite_setOf_schrodingerEigval_eq μ)]

/-- On any connected compact rayless metric multigraph with an edge, `Γ.kirchhoffEigenspace 0`
is `1`-dimensional. -/
theorem finrank_kirchhoffEigenspace_zero_of_isConnected [Nonempty BEdge] (hconn : Γ.IsConnected) :
    Module.finrank ℝ (Γ.kirchhoffEigenspace 0) = 1 := by
  obtain ⟨e₀⟩ := ‹Nonempty BEdge›
  have hfin (e : BEdge) : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (Γ.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (Γ.edgeLen e)
  let c1 : Γ.GraphH1 := WithLp.toLp 2 fun e ↦
    have := hfin e; TauCeti.W1p.const (mu := (volume : Measure ℝ))
      (Omega := ⟨Ioo 0 (Γ.edgeLen e), isOpen_Ioo⟩) (p := 2) 1
  have hrep_c1 (e : BEdge) : TauCeti.W1p.intervalRepresentativeL (p := 2) (Γ.edgeLen_pos e)
      (c1 e) = ContinuousMap.const _ 1 := by
    have := hfin e; change TauCeti.W1p.intervalRepresentativeL (p := 2) (Γ.edgeLen_pos e)
      (TauCeti.W1p.const 1) = _; exact TauCeti.W1p.intervalRepresentativeL_const _ 1
  let u₁ : Γ.FormDomain ∅ := ⟨c1, mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ by
        cases h₁ with
        | ray r _ => exact r.elim
        | outEdge e₁ _ => cases h₂ with
          | ray r _ => exact r.elim
          | outEdge _ _ => simp [halfEdgeTraceL_outEdge, edgeH1RepMap_def, hrep_c1]
          | inEdge _ _ =>
              simp [halfEdgeTraceL_outEdge, halfEdgeTraceL_inEdge, edgeH1RepMap_def, hrep_c1]
        | inEdge e₁ _ => cases h₂ with
          | ray r _ => exact r.elim
          | outEdge _ _ =>
              simp [halfEdgeTraceL_inEdge, halfEdgeTraceL_outEdge, edgeH1RepMap_def, hrep_c1]
          | inEdge _ _ => simp [halfEdgeTraceL_inEdge, edgeH1RepMap_def, hrep_c1],
      fun _ hv ↦ hv.elim⟩⟩
  have hrep1 (e : BEdge) (x : ℝ) : FormDomain.edgeRep u₁ e x = 1 := by
    rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def]
    change (TauCeti.W1p.intervalRepresentativeL (p := 2) (Γ.edgeLen_pos e) (c1 e)) _ = 1
    rw [hrep_c1]; rfl
  have hderiv1 : FormDomain.toDerivL2 u₁ = 0 := by
    apply PiLp.ext; intro e; have := hfin e
    rw [FormDomain.toDerivL2_apply, PiLp.zero_apply]; exact TauCeti.W1p.gradient_const 1
  have hu₁_mem : u₁ ∈ Γ.weakKirchhoffEigenspace 0 := fun w ↦ by
    classical let _ := Fintype.ofFinite V
    rw [Γ.schrodingerForm_apply ∅ 0 0 u₁ w, hderiv1, inner_zero_left,
      sum_integral_zero_graphL2_mul Γ u₁ w]
    simp
  have hspan (u : Γ.weakKirchhoffEigenspace 0) :
      u.val = FormDomain.vertexVal u.val (Γ.src e₀) • u₁ := by
    have h0 := (Γ.mem_weakKirchhoffEigenspace_iff.mp u.property) u.val
    rw [schrodingerForm_kirchhoff_self Γ u.val, zero_mul] at h0
    have hd0 : FormDomain.toDerivL2 u.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hedge_const (e : BEdge) (x : ℝ) (hx : x ∈ Icc 0 (Γ.edgeLen e)) :
        FormDomain.edgeRep u.val e x = FormDomain.vertexVal u.val (Γ.src e) := by
      have hlip := FormDomain.abs_edgeRep_sub_le u.val e hx (left_mem_Icc.mpr (Γ.edgeLen_nonneg e))
      have hde : ‖(FormDomain.toDerivL2 u.val) e‖ = 0 := by rw [hd0, PiLp.zero_apply, norm_zero]
      rw [hde, mul_zero, FormDomain.edgeRep_at_zero] at hlip
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)
    have hwalk {v w : V} (p : Γ.Walk v w) :
        FormDomain.vertexVal u.val v = FormDomain.vertexVal u.val w := by
      induction p with
      | nil _ => rfl
      | consFwd e hs ht _ ih =>
          have hlen := hedge_const e (Γ.edgeLen e) (right_mem_Icc.mpr (Γ.edgeLen_nonneg e))
          rw [FormDomain.edgeRep_at_edgeLen, hs, ht] at hlen; exact hlen.symm.trans ih
      | consBwd e ht hs _ ih =>
          have hlen := hedge_const e (Γ.edgeLen e) (right_mem_Icc.mpr (Γ.edgeLen_nonneg e))
          rw [FormDomain.edgeRep_at_edgeLen, ht, hs] at hlen; exact hlen.trans ih
    refine FormDomain.injective_toL2 ?_; ext e
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep u.val e,
      FormDomain.toL2_ae_eq_edgeRep (FormDomain.vertexVal u.val (Γ.src e₀) • u₁) e,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
    obtain ⟨p⟩ := hconn.2 (Γ.src e) (Γ.src e₀)
    rw [hx1, hx2, FormDomain.edgeRep_smul, hrep1 e x, mul_one,
      hedge_const e x (Ioo_subset_Icc_self hxIoo), hwalk p]
  let eqvR : Γ.weakKirchhoffEigenspace 0 ≃ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ FormDomain.vertexVal u.val (Γ.src e₀)
      map_add' := fun a b ↦ (FormDomain.vertexValL (Γ.src e₀)).map_add a.val b.val
      map_smul' := fun c a ↦ (FormDomain.vertexValL (Γ.src e₀)).map_smul c a.val
      invFun := fun a ↦ ⟨a • u₁, Submodule.smul_mem _ a hu₁_mem⟩
      left_inv := fun u ↦ Subtype.ext (hspan u).symm
      right_inv := fun a ↦ by
        have hv1 : FormDomain.vertexVal u₁ (Γ.src e₀) = 1 := by
          rw [← FormDomain.edgeRep_at_zero u₁ e₀]; exact hrep1 e₀ 0
        change FormDomain.vertexValL (Γ.src e₀) (a • u₁) = a
        rw [map_smul, smul_eq_mul, FormDomain.vertexValL_apply, hv1, mul_one] }
  rw [((Γ.kirchhoffEigenspaceLinearEquiv 0).trans eqvR).finrank_eq, Module.finrank_self]

end BasicKirchhoff

private lemma monotone_eq_of_ncard_fiber_eq {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (ha_fin : ∀ μ : ℝ, { k : ℕ | a k = μ }.Finite)
    (hb_fin : ∀ μ : ℝ, { k : ℕ | b k = μ }.Finite)
    (hcard : ∀ μ : ℝ, { k : ℕ | a k = μ }.ncard = { k : ℕ | b k = μ }.ncard) : a = b := by
  have hstep {f g : ℕ → ℝ} (hg : Monotone g) (hf_fin : ∀ μ : ℝ, { k : ℕ | f k = μ }.Finite)
      (heq : ∀ μ : ℝ, { k : ℕ | f k = μ }.ncard = { k : ℕ | g k = μ }.ncard)
      {n : ℕ} (hih : ∀ j < n, f j = g j) : ¬ f n < g n := by
    intro hlt
    have hTS : { k : ℕ | g k = f n } ⊆ { k : ℕ | f k = f n } := fun k hk ↦ by
      have hkn : k < n := by
        by_contra hge; have hle := hg (not_lt.mp hge); rw [Set.mem_ofPred_eq] at hk; linarith
      change f k = f n; rw [hih k hkn]; exact hk
    exact (Set.ncard_lt_ncard ⟨hTS, fun hST ↦ hlt.ne' (hST rfl)⟩ (hf_fin (f n))).ne
      (heq (f n)).symm
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      exact le_antisymm
        (not_lt.mp (hstep ha hb_fin (fun μ ↦ (hcard μ).symm) fun j hj ↦ (ih j hj).symm))
        (not_lt.mp (hstep hb ha_fin hcard ih))

/-- Two compact rayless metric multigraphs with nonempty edge sets have identical Kirchhoff spectra
iff their strong Kirchhoff eigenspaces have equal dimension at every `μ : ℝ`. -/
theorem schrodingerEigval_eq_iff_forall_finrank_kirchhoffEigenspace_eq
    {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Finite V₁] [Fintype BEdge₁] [Nonempty BEdge₁]
    [Finite V₂] [Fintype BEdge₂] [Nonempty BEdge₂]
    (Γ₁ : MetricGraph V₁ BEdge₁ Empty) (Γ₂ : MetricGraph V₂ BEdge₂ Empty) :
    Γ₁.schrodingerEigval ∅ 0 0 = Γ₂.schrodingerEigval ∅ 0 0 ↔
      ∀ μ : ℝ, Module.finrank ℝ (Γ₁.kirchhoffEigenspace μ) =
        Module.finrank ℝ (Γ₂.kirchhoffEigenspace μ) := by
  refine ⟨fun h μ ↦ ?_, fun h ↦ ?_⟩
  · rw [Γ₁.finrank_kirchhoffEigenspace_eq_ncard_schrodingerEigval μ,
      Γ₂.finrank_kirchhoffEigenspace_eq_ncard_schrodingerEigval μ, h]
  · refine monotone_eq_of_ncard_fiber_eq
      (Γ₁.monotone_schrodingerEigval ∅ 0 0) (Γ₂.monotone_schrodingerEigval ∅ 0 0)
      (Γ₁.finite_setOf_schrodingerEigval_eq) (Γ₂.finite_setOf_schrodingerEigval_eq) fun μ ↦ ?_
    rw [← Γ₁.finrank_kirchhoffEigenspace_eq_ncard_schrodingerEigval μ,
      ← Γ₂.finrank_kirchhoffEigenspace_eq_ncard_schrodingerEigval μ, h μ]

end KirchhoffEigenspace

section Witness

private def completeTwoUniqueEdge : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp⟩

private lemma completeTwoEdgeSet_subsingleton : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := by
  refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ Subtype.ext ?_⟩
  induction z₁ using Sym2.ind with | _ a₁ b₁ =>
  induction z₂ using Sym2.ind with | _ a₂ b₂ =>
  have h1 : a₁ ≠ b₁ := by simpa using hz₁
  have h2 : a₂ ≠ b₂ := by simpa using hz₂
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    first | contradiction | rfl | exact Sym2.eq_swap

private lemma incidHalfEdge_subsingleton_of_subsingleton_edge {V BEdge : Type*}
    {G : MetricGraph V BEdge Empty} [Subsingleton BEdge]
    (hne : ∀ e : BEdge, G.src e ≠ G.tgt e) (v : V) : Subsingleton (G.IncidHalfEdge v) := by
  refine ⟨fun h₁ h₂ ↦ ?_⟩
  cases h₁ with
  | ray r _ => exact r.elim
  | outEdge e₁ hs₁ =>
      cases h₂ with
      | ray r _ => exact r.elim
      | outEdge e₂ _ => obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂; rfl
      | inEdge e₂ ht₂ =>
          obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂
          exact absurd (hs₁.trans ht₂.symm) (hne e₁)
  | inEdge e₁ ht₁ =>
      cases h₂ with
      | ray r _ => exact r.elim
      | outEdge e₂ hs₂ =>
          obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂
          exact absurd (hs₂.trans ht₁.symm) (hne e₁)
      | inEdge e₂ _ => obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂; rfl

private lemma schrodingerEigval_eq_of_formEquiv
    {V₁ BEdge₁ V₂ BEdge₂ : Type*} [Finite V₁] [Fintype BEdge₁] [Nonempty BEdge₁]
    [Finite V₂] [Fintype BEdge₂] [Nonempty BEdge₂]
    {Γ₁ : MetricGraph V₁ BEdge₁ Empty} {Γ₂ : MetricGraph V₂ BEdge₂ Empty}
    (L_form : Γ₁.FormDomain ∅ ≃ₗ[ℝ] Γ₂.FormDomain ∅)
    (hinner_eq : ∀ u w, ⟪FormDomain.toL2 (L_form u), FormDomain.toL2 (L_form w)⟫_ℝ =
      ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ)
    (hform_eq : ∀ u w, Γ₂.schrodingerForm ∅ 0 0 (L_form u) (L_form w) =
      Γ₁.schrodingerForm ∅ 0 0 u w) :
    Γ₁.schrodingerEigval ∅ 0 0 = Γ₂.schrodingerEigval ∅ 0 0 := by
  rw [schrodingerEigval_eq_iff_forall_finrank_kirchhoffEigenspace_eq]; intro μ
  let weakEq : Γ₁.weakKirchhoffEigenspace μ ≃ₗ[ℝ] Γ₂.weakKirchhoffEigenspace μ :=
    { toFun := fun u ↦ ⟨L_form u.val, fun w ↦ by
        have h1 := u.property (L_form.symm w)
        rw [← hform_eq u.val (L_form.symm w), L_form.apply_symm_apply,
          ← hinner_eq u.val (L_form.symm w), L_form.apply_symm_apply] at h1
        exact h1⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      invFun := fun w ↦ ⟨L_form.symm w.val, fun u ↦ by
        rw [← hform_eq (L_form.symm w.val) u, L_form.apply_symm_apply,
          ← hinner_eq (L_form.symm w.val) u, L_form.apply_symm_apply]
        exact w.property (L_form u)⟩
      left_inv := fun u ↦ Subtype.ext (L_form.left_inv u.val)
      right_inv := fun w ↦ Subtype.ext (L_form.right_inv w.val) }
  exact ((Γ₁.kirchhoffEigenspaceLinearEquiv μ).trans
    (weakEq.trans (Γ₂.kirchhoffEigenspaceLinearEquiv μ).symm)).finrank_eq

private lemma completeTwo_schrodingerEigval_eq_segment :
    ((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 1 zero_lt_one).schrodingerEigval ∅ 0 0 =
      (segmentGraph 1 zero_lt_one).schrodingerEigval ∅ 0 0 := by
  let K₂ := (⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 1 zero_lt_one
  let I₁ := segmentGraph 1 zero_lt_one
  have : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := completeTwoEdgeSet_subsingleton
  have : Nonempty (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨completeTwoUniqueEdge⟩
  let e₀ := completeTwoUniqueEdge
  let L_H1 : K₂.GraphH1 ≃ₗ[ℝ] I₁.GraphH1 :=
    { toFun := fun u ↦ WithLp.toLp 2 fun _ ↦ u e₀
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ WithLp.toLp 2 fun _ ↦ w ()
      left_inv := fun u ↦ PiLp.ext fun e ↦ by obtain rfl : e = e₀ := Subsingleton.elim e e₀; rfl
      right_inv := fun w ↦ PiLp.ext fun u ↦ by cases u; rfl }
  have huniq_K₂ := incidHalfEdge_subsingleton_of_subsingleton_edge
    ((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph_src_ne_tgt 1 zero_lt_one)
  have huniq_I₁ := incidHalfEdge_subsingleton_of_subsingleton_edge (G := I₁)
    (fun () ↦ Bool.false_ne_true)
  let L_form : K₂.FormDomain ∅ ≃ₗ[ℝ] I₁.FormDomain ∅ :=
    { toFun := fun u ↦ ⟨L_H1 u.val, mem_formDomainSubmodule_iff.mpr
        ⟨fun v h₁ h₂ ↦ by rw [(huniq_I₁ v).elim h₁ h₂], fun _ hv ↦ hv.elim⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨L_H1.symm w.val, mem_formDomainSubmodule_iff.mpr
        ⟨fun v h₁ h₂ ↦ by rw [(huniq_K₂ v).elim h₁ h₂], fun _ hv ↦ hv.elim⟩⟩
      left_inv := fun u ↦ Subtype.ext (L_H1.left_inv u.val)
      right_inv := fun w ↦ Subtype.ext (L_H1.right_inv w.val) }
  have hinner_eq (u w : K₂.FormDomain ∅) :
      ⟪FormDomain.toL2 (L_form u), FormDomain.toL2 (L_form w)⟫_ℝ =
        ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ := by
    rw [I₁.inner_graphL2_eq_sum, K₂.inner_graphL2_eq_sum,
      Finset.sum_eq_single () (fun u _ hu ↦ (hu (Subsingleton.elim u ())).elim)
        (fun h ↦ (h (Finset.mem_univ ())).elim),
      Finset.sum_eq_single e₀ (fun e _ he ↦ (he (Subsingleton.elim e e₀)).elim)
        (fun h ↦ (h (Finset.mem_univ e₀)).elim)]
    refine integral_congr_ae ?_
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep (L_form u) (),
      FormDomain.toL2_ae_eq_edgeRep (L_form w) (),
      FormDomain.toL2_ae_eq_edgeRep u e₀, FormDomain.toL2_ae_eq_edgeRep w e₀] with x h1 h2 h3 h4
    have hr (z : K₂.FormDomain ∅) :
        FormDomain.edgeRep (L_form z) () x = FormDomain.edgeRep z e₀ x := by
      rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def,
        FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def]
      rfl
    rw [h1, h2, h3, h4, hr u, hr w]
  have hform_eq (u w : K₂.FormDomain ∅) :
      I₁.schrodingerForm ∅ 0 0 (L_form u) (L_form w) = K₂.schrodingerForm ∅ 0 0 u w := by
    classical
    rw [I₁.schrodingerForm_apply, K₂.schrodingerForm_apply, I₁.inner_graphL2_eq_sum,
      K₂.inner_graphL2_eq_sum, sum_integral_zero_graphL2_mul I₁, sum_integral_zero_graphL2_mul K₂]
    simp only [add_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single () (fun u _ hu ↦ (hu (Subsingleton.elim u ())).elim)
        (fun h ↦ (h (Finset.mem_univ ())).elim),
      Finset.sum_eq_single e₀ (fun e _ he ↦ (he (Subsingleton.elim e e₀)).elim)
        (fun h ↦ (h (Finset.mem_univ e₀)).elim)]
    have hgrad_ae (z : K₂.FormDomain ∅) :
        (FormDomain.toDerivL2 (L_form z) () : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
          FormDomain.toDerivL2 z e₀ := by
      rw [FormDomain.toDerivL2_apply, FormDomain.toDerivL2_apply]
      rfl
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae u, hgrad_ae w] with x hu hw
    rw [hu, hw]
  exact schrodingerEigval_eq_of_formEquiv L_form hinner_eq hform_eq

/-- Concrete `[Nontrivial]` witness comparing `(⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 1`
with `segmentGraph 1`: nontrivial ground eigenspace of dimension `1`, trivial eigenspace at
`μ = -1`, `CombIso`, and identical ordered Kirchhoff spectra. -/
theorem exists_completeTwo_equilateral_kirchhoff_witness :
    let K₂ := (⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 1 zero_lt_one
    let I₁ := segmentGraph 1 zero_lt_one
    Nontrivial K₂.Point ∧ Nontrivial (K₂.kirchhoffEigenspace 0) ∧
      Module.finrank ℝ (K₂.kirchhoffEigenspace 0) = 1 ∧ K₂.kirchhoffEigenspace (-1) = ⊥ ∧
      Nonempty (CombIso K₂ I₁) ∧ K₂.schrodingerEigval ∅ 0 0 = I₁.schrodingerEigval ∅ 0 0 := by
  dsimp only
  have : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := completeTwoEdgeSet_subsingleton
  have : Nonempty (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨completeTwoUniqueEdge⟩
  have hfin0 : Module.finrank ℝ
      (((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 1 zero_lt_one).kirchhoffEigenspace 0) =
      1 :=
    ((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 1
      zero_lt_one).finrank_kirchhoffEigenspace_zero_of_isConnected
      ((SimpleGraph.connected_top (V := Fin 2)).toEquilateralMetricGraph_isConnected 1 zero_lt_one)
  exact ⟨inferInstance, Module.nontrivial_of_finrank_pos (by rw [hfin0]; exact Nat.one_pos),
    hfin0, ((⊤ : SimpleGraph (Fin 2)).toEquilateralMetricGraph 1
      zero_lt_one).kirchhoffEigenspace_eq_bot_of_neg (by norm_num),
    ⟨completeTwoEquilateralCombIsoSegment 1 zero_lt_one⟩, completeTwo_schrodingerEigval_eq_segment⟩

end Witness

end MetricGraph
