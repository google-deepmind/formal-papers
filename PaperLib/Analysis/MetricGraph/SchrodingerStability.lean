module

public import PaperLib.Analysis.MetricGraph.Schrodinger

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Spectral Monotonicity, Shift Identities, and Weak-$L^2$ Stability on Metric Graphs

This module establishes form monotonicity, constant-potential shift identities, $L^\infty$-Lipschitz
stability, multiplicative shifted-form sandwich estimates, and weak-$L^2$ and strong-$L^2$ spectral
continuity for the Courant--Fischer eigenvalues `MetricGraph.schrodingerEigval` of mixed-Dirichlet
and $\delta$-coupled Schrödinger operators on compact rayless metric multigraphs
`G : MetricGraph V BEdge Empty`:

1. **Form comparison and constant-potential shifts**: monotonicity of eigenvalues under pointwise
   comparison of Schrödinger quadratic forms `MetricGraph.schrodingerEigval_le_of_form_le`,
   constant $L^2$ potentials `MetricGraph.constGraphL2`, and the exact constant shift identity
   `MetricGraph.schrodingerEigval_add_const`.
2. **$L^\infty$-Lipschitz and shifted-form sandwich bounds**: uniform eigenvalue perturbation
   bound `MetricGraph.abs_schrodingerEigval_sub_le_of_ae_abs_sub_le` and multiplicative
   shifted-form sandwich `MetricGraph.abs_schrodingerEigval_sub_le_of_shiftedForm_sandwich`.
3. **Weak-$L^2$ and strong-$L^2$ spectral continuity**: sequential weak-$L^2$ continuity
   `MetricGraph.tendsto_schrodingerEigval_of_tendsto_weak` (without simplicity assumptions) and
   strong-$L^2$ continuity `MetricGraph.continuous_schrodingerEigval`.
4. **Concrete ground-state and Dirichlet sharpness witnesses**: exact Kirchhoff ground eigenvalue
   `MetricGraph.schrodingerEigval_empty_zero_zero` and explicit witnesses on `segmentGraph`
   computing `λ₀(0) = 0`, `λ₀(c) = c`, and strict positivity `0 < λ₀` under a Dirichlet vertex
   condition.

## Main declarations

- `MetricGraph.schrodingerEigval_le_of_form_le`, `MetricGraph.constGraphL2`,
  `MetricGraph.schrodingerEigval_add_const`
- `MetricGraph.abs_schrodingerEigval_sub_le_of_ae_abs_sub_le`,
  `MetricGraph.abs_schrodingerEigval_sub_le_of_shiftedForm_sandwich`
- `MetricGraph.tendsto_schrodingerEigval_of_tendsto_weak`,
  `MetricGraph.continuous_schrodingerEigval`
- `MetricGraph.schrodingerEigval_empty_zero_zero`,
  `MetricGraph.segmentGraph_schrodingerEigval_zero_eq_zero`,
  `MetricGraph.segmentGraph_schrodingerEigval_constGraphL2_zero_eq`,
  `MetricGraph.segmentGraph_dirichlet_schrodingerEigval_zero_pos`
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
private noncomputable local instance instNormedAddCommGroupFormDomainStability
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
private noncomputable local instance instInnerProductSpaceFormDomainStability
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

section Stability

variable {V BEdge : Type*} [Fintype BEdge]

private lemma exists_mem_ne_zero_of_finrank_eq_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) {k : ℕ} (hfin : Module.finrank ℝ S = k + 1) :
    ∃ u ∈ S, u ≠ 0 := by
  have hne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private lemma nonempty_courantFischer_set [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } }.Nonempty := by
  obtain ⟨basis, eigvec, -, -, hJ, -⟩ := G.exists_schrodinger_eigenbasis D α q
  let v : Fin (k + 1) → G.FormDomain D := fun j ↦ eigvec j.val
  have horth : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (v j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show v i = eigvec i.val from rfl, show v j = eigvec j.val from rfl, hJ, hJ,
      orthonormal_iff_ite.mp basis.orthonormal i.val j.val]
    simp [Fin.ext_iff]
  have hlin : LinearIndependent ℝ v :=
    horth.linearIndependent.of_comp (FormDomain.toL2 (G := G) (D := D)).toLinearMap
  exact ⟨_, Submodule.span ℝ (Set.range v),
    by rw [finrank_span_eq_card hlin, Fintype.card_fin], rfl⟩

private lemma bddBelow_courantFischer_set [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    BddBelow { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } } := by
  refine ⟨-G.schrodingerShift D α q, ?_⟩
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_eq_succ E hfinE
  have hcoerc := G.half_norm_sq_le_shiftedSchrodingerForm D α q le_rfl u₀
  rw [G.shiftedSchrodingerForm_apply, real_inner_self_eq_norm_sq] at hcoerc
  have hq0 : -G.schrodingerShift D α q ≤
      G.schrodingerForm D α q u₀ u₀ / ‖FormDomain.toL2 u₀‖ ^ 2 := by
    rw [le_div_iff₀ (norm_toL2_sq_pos hu₀_ne)]
    linarith [sq_nonneg ‖u₀‖]
  exact hq0.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u₀, hu₀_mem, hu₀_ne, rfl⟩)

/-! ### 1. Form comparison, constant potentials, and shift identity -/

/-- **Variational form monotonicity**: if `a₁(u, u) ≤ a₂(u, u)` for all `u ∈ G.FormDomain D`, then
`schrodingerEigval G D α₁ q₁ k ≤ schrodingerEigval G D α₂ q₂ k` for every `k : ℕ`. -/
theorem schrodingerEigval_le_of_form_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α₁ α₂ : V → ℝ) (q₁ q₂ : G.GraphL2)
    (hle : ∀ u : G.FormDomain D, G.schrodingerForm D α₁ q₁ u u ≤ G.schrodingerForm D α₂ q₂ u u)
    (k : ℕ) :
    G.schrodingerEigval D α₁ q₁ k ≤ G.schrodingerEigval D α₂ q₂ k := by
  rw [schrodingerEigval_def, schrodingerEigval_def]
  refine le_csInf (nonempty_courantFischer_set G D α₂ q₂ k) ?_
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_eq_succ E hfinE
  refine (csInf_le (bddBelow_courantFischer_set G D α₁ q₁ k) ⟨E, hfinE, rfl⟩).trans ?_
  refine csSup_le ⟨_, u₀, hu₀_mem, hu₀_ne, rfl⟩ ?_
  rintro _ ⟨u, huE, hu0, rfl⟩
  have hle_div : G.schrodingerForm D α₁ q₁ u u / ‖FormDomain.toL2 u‖ ^ 2 ≤
      G.schrodingerForm D α₂ q₂ u u / ‖FormDomain.toL2 u‖ ^ 2 :=
    div_le_div_of_nonneg_right (hle u) (sq_nonneg _)
  exact hle_div.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u, huE, hu0, rfl⟩)

omit [Fintype BEdge] in
/-- Constant potential `c` in `G.GraphL2`. -/
noncomputable def constGraphL2 (G : MetricGraph V BEdge Empty) (c : ℝ) : G.GraphL2 :=
  G.graphL2OfContinuousOn (f := fun _ _ ↦ c) (fun _ ↦ continuousOn_const)

omit [Fintype BEdge] in
lemma constGraphL2_def (G : MetricGraph V BEdge Empty) (c : ℝ) :
    G.constGraphL2 c =
      G.graphL2OfContinuousOn (f := fun _ _ ↦ c) (fun _ ↦ continuousOn_const) := by
  rfl

omit [Fintype BEdge] in
/-- Almost-everywhere constant representative of `G.constGraphL2 c` on each bounded edge. -/
lemma constGraphL2_ae_eq (G : MetricGraph V BEdge Empty) (c : ℝ) (e : BEdge) :
    (G.constGraphL2 c e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] fun _ ↦ c :=
  G.graphL2OfContinuousOn_ae_eq (f := fun _ _ ↦ c) (fun _ ↦ continuousOn_const) e

/-- Adding a constant potential `c` shifts the diagonal Schrödinger form by `c * ‖J u‖²`. -/
@[simp, grind =]
theorem schrodingerForm_add_constGraphL2 [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) (c : ℝ) (u : G.FormDomain D) :
    G.schrodingerForm D α (q + G.constGraphL2 c) u u =
      G.schrodingerForm D α q u u + c * ‖FormDomain.toL2 u‖ ^ 2 := by
  have hsub := G.schrodingerForm_sub_self D α (q + G.constGraphL2 c) q u
  rw [add_sub_cancel_left, FormDomain.inner_sqToL2_eq_sum] at hsub
  have hconst : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      G.constGraphL2 c e x * (FormDomain.edgeRep u e x) ^ 2 =
      c * ‖FormDomain.toL2 u‖ ^ 2 := by
    rw [G.norm_sq_graphL2_eq_sum (FormDomain.toL2 u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [G.constGraphL2_ae_eq c e, FormDomain.toL2_ae_eq_edgeRep u e] with x hc hu
    rw [hc, hu]
  linarith

/-- The shifted diagonal form `shiftedSchrodingerForm D α q c u u` equals the diagonal form for
potential `q + G.constGraphL2 c`. -/
lemma shiftedSchrodingerForm_self_eq_add_constGraphL2 [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) (c : ℝ) (u : G.FormDomain D) :
    G.shiftedSchrodingerForm D α q c u u =
      G.schrodingerForm D α (q + G.constGraphL2 c) u u := by
  rw [G.shiftedSchrodingerForm_apply, real_inner_self_eq_norm_sq,
    G.schrodingerForm_add_constGraphL2]

private lemma sSup_image_add_const {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) (c : ℝ) :
    sSup ((· + c) '' s) = sSup s + c := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hbdd hx]
  · have hbdd' : BddAbove ((· + c) '' s) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨M + c, by rintro _ ⟨y, hy, rfl⟩; linarith [hM hy]⟩
    have hle : sSup s ≤ sSup ((· + c) '' s) - c :=
      csSup_le hne fun x hx ↦ by linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]
    linarith

private lemma sInf_image_add_const {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddBelow s) (c : ℝ) :
    sInf ((· + c) '' s) = sInf s + c := by
  refine le_antisymm ?_ ?_
  · have hbdd' : BddBelow ((· + c) '' s) := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨m + c, by rintro _ ⟨y, hy, rfl⟩; linarith [hm hy]⟩
    have hge : sInf ((· + c) '' s) - c ≤ sInf s :=
      le_csInf hne fun x hx ↦ by linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
    linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [csInf_le hbdd hx]

/-- **Shift identity**: adding a constant potential `c` shifts every eigenvalue by `+ c`. -/
theorem schrodingerEigval_add_const [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (c : ℝ) (k : ℕ) :
    G.schrodingerEigval D α (q + G.constGraphL2 c) k = G.schrodingerEigval D α q k + c := by
  rw [schrodingerEigval_def (q := q + G.constGraphL2 c), schrodingerEigval_def (q := q)]
  let S₁ : Set ℝ := { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
    r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
      s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } }
  have hsup_eq (E : Submodule ℝ (G.FormDomain D)) (hfinE : Module.finrank ℝ E = k + 1) :
      sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α (q + G.constGraphL2 c) u u / ‖FormDomain.toL2 u‖ ^ 2 } =
      sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } + c := by
    have : FiniteDimensional ℝ E :=
      Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_eq_succ E hfinE
    let R₁ : Set ℝ := { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
      s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 }
    have hR_eq : { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α (q + G.constGraphL2 c) u u / ‖FormDomain.toL2 u‖ ^ 2 } =
        (· + c) '' R₁ := by
      ext s
      constructor
      · rintro ⟨u, huE, hu0, rfl⟩
        refine ⟨G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2, ⟨u, huE, hu0, rfl⟩, ?_⟩
        rw [G.schrodingerForm_add_constGraphL2, add_div,
          mul_div_cancel_right₀ c (norm_toL2_sq_pos hu0).ne']
      · rintro ⟨_, ⟨u, huE, hu0, rfl⟩, rfl⟩
        refine ⟨u, huE, hu0, ?_⟩
        rw [G.schrodingerForm_add_constGraphL2, add_div,
          mul_div_cancel_right₀ c (norm_toL2_sq_pos hu0).ne']
    rw [hR_eq]
    have hR₁_ne : R₁.Nonempty := ⟨_, u₀, hu₀_mem, hu₀_ne, rfl⟩
    exact sSup_image_add_const hR₁_ne (bddAbove_rayleigh_on_finiteDimensional E) c
  have hset : { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α (q + G.constGraphL2 c) u u / ‖FormDomain.toL2 u‖ ^ 2 } } =
      (· + c) '' S₁ := by
    ext r
    constructor
    · rintro ⟨E, hfinE, rfl⟩
      exact ⟨_, ⟨E, hfinE, rfl⟩, (hsup_eq E hfinE).symm⟩
    · rintro ⟨_, ⟨E, hfinE, rfl⟩, rfl⟩
      exact ⟨E, hfinE, (hsup_eq E hfinE).symm⟩
  rw [hset]
  exact sInf_image_add_const (nonempty_courantFischer_set G D α q k)
    (bddBelow_courantFischer_set G D α q k) c

/-! ### 2. $L^\infty$-Lipschitz stability and multiplicative shifted-form sandwich -/

/-- **$L^\infty$-Lipschitz eigenvalue bound**: if `|q₁ e x - q₂ e x| ≤ M` almost everywhere on every
bounded edge `e`, then `|schrodingerEigval G D α q₁ k - schrodingerEigval G D α q₂ k| ≤ M`. -/
theorem abs_schrodingerEigval_sub_le_of_ae_abs_sub_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₁ q₂ : G.GraphL2)
    {M : ℝ} (hM : ∀ e : BEdge, ∀ᵐ x ∂volume.restrict (Ioo 0 (G.edgeLen e)), |q₁ e x - q₂ e x| ≤ M)
    (k : ℕ) :
    |G.schrodingerEigval D α q₁ k - G.schrodingerEigval D α q₂ k| ≤ M := by
  have hform_le (p₁ p₂ : G.GraphL2)
      (hp : ∀ e : BEdge, ∀ᵐ x ∂volume.restrict (Ioo 0 (G.edgeLen e)), p₁ e x - p₂ e x ≤ M)
      (u : G.FormDomain D) :
      G.schrodingerForm D α p₁ u u ≤ G.schrodingerForm D α (p₂ + G.constGraphL2 M) u u := by
    have h1 := G.schrodingerForm_sub_self D α p₁ (p₂ + G.constGraphL2 M) u
    rw [FormDomain.inner_sqToL2_eq_sum] at h1
    have hnonpos : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (p₁ - (p₂ + G.constGraphL2 M)) e x * (FormDomain.edgeRep u e x) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun e _ ↦ integral_nonpos_of_ae ?_
      filter_upwards [hp e, Lp.coeFn_sub (p₁ e) ((p₂ + G.constGraphL2 M) e),
        Lp.coeFn_add (p₂ e) (G.constGraphL2 M e), G.constGraphL2_ae_eq M e]
        with x hx hsub hadd hc
      have hpe : (p₁ - (p₂ + G.constGraphL2 M)) e x = p₁ e x - (p₂ e x + M) := by
        change (p₁ e - (p₂ + G.constGraphL2 M) e) x = _
        rw [hsub, Pi.sub_apply]
        have ha : ((p₂ + G.constGraphL2 M) e : ℝ → ℝ) x = p₂ e x + M := by
          change (p₂ e + G.constGraphL2 M e) x = _
          rw [hadd, Pi.add_apply, hc]
        rw [ha]
      rw [hpe]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hle := G.schrodingerEigval_le_of_form_le D α α q₁ (q₂ + G.constGraphL2 M)
      (hform_le q₁ q₂ fun e ↦ (hM e).mono fun x hx ↦ (le_abs_self _).trans hx) k
    rw [G.schrodingerEigval_add_const] at hle
    linarith
  · have hle := G.schrodingerEigval_le_of_form_le D α α q₂ (q₁ + G.constGraphL2 M)
      (hform_le q₂ q₁ fun e ↦ (hM e).mono fun x hx ↦
        (le_abs_self _).trans (by rwa [abs_sub_comm])) k
    rw [G.schrodingerEigval_add_const] at hle
    linarith

private lemma schrodingerEigval_le_mul_of_form_le_mul [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) {a : ℝ} (ha : 0 < a)
    {p₁ p₂ : G.GraphL2}
    (hp : ∀ u : G.FormDomain D,
      G.schrodingerForm D α p₁ u u ≤ a * G.schrodingerForm D α p₂ u u)
    (k : ℕ) :
    G.schrodingerEigval D α p₁ k ≤ a * G.schrodingerEigval D α p₂ k := by
  rw [schrodingerEigval_def (q := p₁), schrodingerEigval_def (q := p₂), ← div_le_iff₀' ha]
  refine le_csInf (nonempty_courantFischer_set G D α p₂ k) ?_
  rintro _ ⟨E, hfinE, rfl⟩
  rw [div_le_iff₀' ha]
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_eq_succ E hfinE
  refine (csInf_le (bddBelow_courantFischer_set G D α p₁ k) ⟨E, hfinE, rfl⟩).trans ?_
  refine csSup_le ⟨_, u₀, hu₀_mem, hu₀_ne, rfl⟩ ?_
  rintro _ ⟨u, huE, hu0, rfl⟩
  have hdiv : G.schrodingerForm D α p₁ u u / ‖FormDomain.toL2 u‖ ^ 2 ≤
      a * (G.schrodingerForm D α p₂ u u / ‖FormDomain.toL2 u‖ ^ 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hp u) (sq_nonneg _)
  exact hdiv.trans (mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u, huE, hu0, rfl⟩) ha.le)

/-- **Multiplicative shifted-form sandwich for eigenvalues**: if
`(1 - θ) b_{q,c}(u, u) ≤ b_{q',c}(u, u) ≤ (1 + θ) b_{q,c}(u, u)` for all `u` with `0 ≤ θ < 1`, then
`|schrodingerEigval G D α q' k - schrodingerEigval G D α q k| ≤
  θ * (schrodingerEigval G D α q k + c)`. -/
theorem abs_schrodingerEigval_sub_le_of_shiftedForm_sandwich [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q q' : G.GraphL2)
    {c θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hlow : ∀ u : G.FormDomain D,
      (1 - θ) * G.shiftedSchrodingerForm D α q c u u ≤ G.shiftedSchrodingerForm D α q' c u u)
    (hhigh : ∀ u : G.FormDomain D,
      G.shiftedSchrodingerForm D α q' c u u ≤ (1 + θ) * G.shiftedSchrodingerForm D α q c u u)
    (k : ℕ) :
    |G.schrodingerEigval D α q' k - G.schrodingerEigval D α q k| ≤
      θ * (G.schrodingerEigval D α q k + c) := by
  have h1m : 0 < 1 - θ := by linarith
  have h1p : 0 < 1 + θ := by linarith
  have hup : G.schrodingerEigval D α (q' + G.constGraphL2 c) k ≤
      (1 + θ) * G.schrodingerEigval D α (q + G.constGraphL2 c) k :=
    schrodingerEigval_le_mul_of_form_le_mul G D α h1p (fun u ↦ by
      rw [← G.shiftedSchrodingerForm_self_eq_add_constGraphL2,
        ← G.shiftedSchrodingerForm_self_eq_add_constGraphL2]
      exact hhigh u) k
  have hdn' : G.schrodingerEigval D α (q + G.constGraphL2 c) k ≤
      (1 - θ)⁻¹ * G.schrodingerEigval D α (q' + G.constGraphL2 c) k :=
    schrodingerEigval_le_mul_of_form_le_mul G D α (inv_pos.2 h1m) (fun u ↦ by
      rw [← G.shiftedSchrodingerForm_self_eq_add_constGraphL2,
        ← G.shiftedSchrodingerForm_self_eq_add_constGraphL2]
      exact (le_inv_mul_iff₀ h1m).mpr (hlow u)) k
  have hdn : (1 - θ) * G.schrodingerEigval D α (q + G.constGraphL2 c) k ≤
      G.schrodingerEigval D α (q' + G.constGraphL2 c) k :=
    (le_inv_mul_iff₀ h1m).mp hdn'
  simp only [G.schrodingerEigval_add_const] at hup hdn
  rw [abs_le]
  constructor <;> linarith

/-! ### 3. Weak-$L^2$ and strong-$L^2$ spectral continuity -/

/-- **Weak-$L^2$ spectral continuity**: if `q_n ⇀ q` weakly in `G.GraphL2`, then for every fixed
index `k : ℕ`, `schrodingerEigval G D α (q_n n) k → schrodingerEigval G D α q k` (counting
multiplicities, with no simplicity assumption). -/
theorem tendsto_schrodingerEigval_of_tendsto_weak [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ)
    {q_n : ℕ → G.GraphL2} {q : G.GraphL2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ G.GraphL2 (q_n n)) atTop
      (𝓝 (toWeakSpace ℝ G.GraphL2 q)))
    (k : ℕ) :
    Tendsto (fun n ↦ G.schrodingerEigval D α (q_n n) k) atTop
      (𝓝 (G.schrodingerEigval D α q k)) := by
  let h : ℕ → G.GraphL2 := fun n ↦ q_n n - q
  have hh_weak : Tendsto (fun n ↦ toWeakSpace ℝ G.GraphL2 (h n)) atTop
      (𝓝 (toWeakSpace ℝ G.GraphL2 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
    intro f
    simpa only [h, map_sub, map_zero, sub_self] using (hweak f).sub_const (f q)
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : G.GraphL2)).mp
    hh_weak.isBounded_range_of_toWeakSpace
  have hM_norm (n : ℕ) : ‖h n‖ ≤ max M 0 :=
    (mem_closedBall_zero_iff.mp (hM (mem_range_self n))).trans (le_max_left M 0)
  let K : Set G.GraphL2 := closure (FormDomain.sqToL2 ''
    Metric.closedBall (0 : G.FormDomain D) 1)
  have hK_cpt : IsCompact K := FormDomain.isCompact_closure_image_sqToL2_closedBall
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ u : G.FormDomain D, |⟪h n, FormDomain.sqToL2 u⟫_ℝ| ≤ ε * ‖u‖ ^ 2 := by
    intro ε hε
    let M' := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    let δ := ε / (2 * M')
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨F, -, hFfin, hcover⟩ := hK_cpt.elim_finite_subcover_image
      (b := K) (c := fun f ↦ Metric.ball f δ) (fun _ _ ↦ Metric.isOpen_ball)
      (fun f hf ↦ mem_iUnion₂.mpr ⟨f, hf, Metric.mem_ball_self hδ⟩)
    have hfin_lim : ∀ᶠ n in atTop, ∀ f ∈ F, |⟪h n, f⟫_ℝ| < ε / 2 := by
      refine hFfin.eventually_all.mpr fun f _ ↦ ?_
      have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hh_weak
        (innerSL ℝ f)
      simp only [innerSL_apply_apply, inner_zero_right] at heval
      have hdist := (Metric.tendsto_nhds.mp heval) (ε / 2) (half_pos hε)
      filter_upwards [hdist] with n hn
      rwa [Real.dist_eq, sub_zero, real_inner_comm] at hn
    filter_upwards [hfin_lim] with n hn u
    rcases eq_or_ne u 0 with rfl | hu0
    · have h0 : FormDomain.sqToL2 (0 : G.FormDomain D) = 0 := by
        ext e
        filter_upwards [FormDomain.sqToL2_ae_eq (0 : G.FormDomain D) e,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx h0x
        rw [hx, FormDomain.edgeRep_zero, sq, zero_mul]
        exact h0x.symm
      rw [h0, inner_zero_right, abs_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : G.FormDomain D := ‖u‖⁻¹ • u
      have hv_ball : v ∈ Metric.closedBall (0 : G.FormDomain D) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hvK : FormDomain.sqToL2 v ∈ K := subset_closure ⟨v, hv_ball, rfl⟩
      obtain ⟨f₀, hf₀F, hf₀_dist⟩ := mem_iUnion₂.mp (hcover hvK)
      have hsplit : ⟪h n, FormDomain.sqToL2 v⟫_ℝ =
          ⟪h n, f₀⟫_ℝ + ⟪h n, FormDomain.sqToL2 v - f₀⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have hv_bound : |⟪h n, FormDomain.sqToL2 v⟫_ℝ| ≤ ε := by
        rw [hsplit]
        have h1 : |⟪h n, f₀⟫_ℝ| ≤ ε / 2 := (hn f₀ hf₀F).le
        have h2 : |⟪h n, FormDomain.sqToL2 v - f₀⟫_ℝ| ≤ ε / 2 := by
          calc
            |⟪h n, FormDomain.sqToL2 v - f₀⟫_ℝ|
              ≤ ‖h n‖ * ‖FormDomain.sqToL2 v - f₀‖ := abs_real_inner_le_norm _ _
            _ ≤ M' * δ := by
                refine mul_le_mul ?_ ?_ (norm_nonneg _) hM'_pos.le
                · linarith [hM_norm n]
                · have hd := Metric.mem_ball.mp hf₀_dist
                  rw [dist_eq_norm] at hd
                  exact hd.le
            _ = ε / 2 := by
                dsimp only [δ]
                field_simp [hM'_pos.ne']
        exact (abs_add_le _ _).trans (by linarith)
      have hsq_hom : FormDomain.sqToL2 u = (‖u‖ ^ 2) • FormDomain.sqToL2 v := by
        ext e
        filter_upwards [FormDomain.sqToL2_ae_eq u e,
          Lp.coeFn_smul (‖u‖ ^ 2) (FormDomain.sqToL2 v e),
          FormDomain.sqToL2_ae_eq v e] with x hu_ae hsmul hv_ae
        have hsmul' : ((‖u‖ ^ 2 • FormDomain.sqToL2 v) e : ℝ → ℝ) x =
            ‖u‖ ^ 2 * FormDomain.sqToL2 v e x := by
          change (‖u‖ ^ 2 • FormDomain.sqToL2 v e) x = _
          rw [hsmul, Pi.smul_apply, smul_eq_mul]
        rw [hu_ae, hsmul', hv_ae]
        simp only [v, FormDomain.edgeRep_smul]
        field_simp [hnorm_pos.ne']
      rw [hsq_hom, inner_smul_right, abs_mul, abs_of_pos (sq_pos_of_pos hnorm_pos), mul_comm]
      exact mul_le_mul_of_nonneg_right hv_bound (sq_nonneg _)
  set c := G.schrodingerShift D α q
  have hpos_lam : 0 < G.schrodingerEigval D α q k + c :=
    G.schrodingerEigval_add_shift_pos D α q le_rfl k
  rw [Metric.tendsto_nhds]
  intro η hη
  let θ := min (1 / 2) (η / (2 * (G.schrodingerEigval D α q k + c)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  filter_upwards [hunif (θ / 2) (half_pos hθ_pos)] with n hn
  have hsand : ∀ u : G.FormDomain D,
      |G.shiftedSchrodingerForm D α (q_n n) c u u - G.shiftedSchrodingerForm D α q c u u| ≤
        θ * G.shiftedSchrodingerForm D α q c u u := by
    intro u
    have hdiff : G.shiftedSchrodingerForm D α (q_n n) c u u -
        G.shiftedSchrodingerForm D α q c u u = ⟪h n, FormDomain.sqToL2 u⟫_ℝ := by
      rw [G.shiftedSchrodingerForm_apply, G.shiftedSchrodingerForm_apply,
        add_sub_add_right_eq_sub, G.schrodingerForm_sub_self]
    rw [hdiff]
    calc
      |⟪h n, FormDomain.sqToL2 u⟫_ℝ|
        ≤ (θ / 2) * ‖u‖ ^ 2 := hn u
      _ = θ * ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by ring
      _ ≤ θ * G.shiftedSchrodingerForm D α q c u u :=
          mul_le_mul_of_nonneg_left
            (G.half_norm_sq_le_shiftedSchrodingerForm D α q le_rfl u) hθ_pos.le
  have heig_le := G.abs_schrodingerEigval_sub_le_of_shiftedForm_sandwich D α q (q_n n)
    hθ_pos.le hθ_lt1
    (fun u ↦ by linarith [(abs_le.mp (hsand u)).1])
    (fun u ↦ by linarith [(abs_le.mp (hsand u)).2]) k
  rw [Real.dist_eq]
  refine heig_le.trans_lt ?_
  have hθ_bound : θ ≤ η / (2 * (G.schrodingerEigval D α q k + c)) := min_le_right _ _
  calc
    θ * (G.schrodingerEigval D α q k + c)
      ≤ η / (2 * (G.schrodingerEigval D α q k + c)) * (G.schrodingerEigval D α q k + c) :=
        mul_le_mul_of_nonneg_right hθ_bound hpos_lam.le
    _ = η / 2 := by field_simp [hpos_lam.ne']
    _ < η := half_lt_self hη

/-- **Strong-$L^2$ spectral continuity**: for every fixed index `k : ℕ`, the eigenvalue map
`q ↦ G.schrodingerEigval D α q k` is continuous on `G.GraphL2`. -/
theorem continuous_schrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (k : ℕ) :
    Continuous (fun q : G.GraphL2 ↦ G.schrodingerEigval D α q k) := by
  rw [continuous_iff_seqContinuous]
  intro q_n q hq
  refine G.tendsto_schrodingerEigval_of_tendsto_weak D α ?_ k
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact fun f ↦ (f.continuous.tendsto q).comp hq

/-! ### 4. Ground-state Kirchhoff identity and concrete witnesses on `segmentGraph` -/

private lemma schrodingerForm_zero_eq_norm_deriv_sq [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (u : G.FormDomain D) :
    G.schrodingerForm D 0 0 u u = ‖FormDomain.toDerivL2 u‖ ^ 2 := by
  let _ := Fintype.ofFinite V
  classical
  rw [G.schrodingerForm_apply, real_inner_self_eq_norm_sq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep u e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hzero : (fun x ↦ ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep u e x) =ᵐ[volume.restrict
          (Ioo 0 (G.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hzero, integral_zero]
  simp only [PiLp.zero_apply, hpot, add_zero]

/-- On any compact rayless metric multigraph `G` with `[Finite V] [Fintype BEdge] [Nonempty BEdge]`,
the pure Kirchhoff Laplacian (`D = ∅`, `α = 0`, `q = 0`) has ground eigenvalue `λ₀ = 0`. -/
theorem schrodingerEigval_empty_zero_zero [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    G.schrodingerEigval ∅ 0 0 0 = 0 := by
  have hge : 0 ≤ G.schrodingerEigval ∅ 0 0 0 := by
    rw [schrodingerEigval_def]
    refine le_csInf (nonempty_courantFischer_set G ∅ 0 0 0) ?_
    rintro _ ⟨E, hfinE, rfl⟩
    have : FiniteDimensional ℝ E :=
      Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_eq_succ E hfinE
    have hq0 : 0 ≤ G.schrodingerForm ∅ 0 0 u₀ u₀ / ‖FormDomain.toL2 u₀‖ ^ 2 := by
      rw [schrodingerForm_zero_eq_norm_deriv_sq]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    exact hq0.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u₀, hu₀_mem, hu₀_ne, rfl⟩)
  -- Constant function `1` lies in `G.FormDomain ∅` with zero weak derivative.
  let c1 : G.GraphH1 := WithLp.toLp 2 fun e ↦
    have : IsFiniteMeasure (volume.restrict
        ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
    TauCeti.W1p.const (mu := (volume : Measure ℝ))
      (Omega := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (p := 2) 1
  have htrace1 (v : V) (h : G.IncidHalfEdge v) : G.halfEdgeTraceL h c1 = 1 := by
    cases h with
    | outEdge e _ =>
        have : IsFiniteMeasure (volume.restrict
            ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
          Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
        rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
        change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos e)
          (TauCeti.W1p.const 1) _ = 1
        rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos e) 1]
        rfl
    | inEdge e _ =>
        have : IsFiniteMeasure (volume.restrict
            ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
          Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
        rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def]
        change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos e)
          (TauCeti.W1p.const 1) _ = 1
        rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos e) 1]
        rfl
    | ray r _ => exact r.elim
  have hc1_mem : c1 ∈ G.formDomainSubmodule ∅ :=
    mem_formDomainSubmodule_iff.mpr
      ⟨fun v h₁ h₂ ↦ (htrace1 v h₁).trans (htrace1 v h₂).symm, fun _ hv ↦ hv.elim⟩
  let u₁ : G.FormDomain ∅ := ⟨c1, hc1_mem⟩
  have hu₁_ne : u₁ ≠ 0 := by
    obtain ⟨e₀⟩ := ‹Nonempty BEdge›
    intro h0
    have : IsFiniteMeasure (volume.restrict
        ((⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e₀)
    have heval : FormDomain.edgeRep u₁ e₀ 0 = 1 := by
      rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def]
      change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos e₀)
        (TauCeti.W1p.const 1) _ = 1
      rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos e₀) 1]
      rfl
    rw [h0, FormDomain.edgeRep_zero] at heval
    norm_num at heval
  have hderiv1 : FormDomain.toDerivL2 u₁ = 0 := by
    apply PiLp.ext
    intro e
    have : IsFiniteMeasure (volume.restrict
        ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
    rw [FormDomain.toDerivL2_apply, PiLp.zero_apply]
    exact TauCeti.W1p.gradient_const 1
  let E₁ : Submodule ℝ (G.FormDomain ∅) := Submodule.span ℝ {u₁}
  have hfin_E₁ : Module.finrank ℝ E₁ = 0 + 1 := by
    rw [zero_add, finrank_span_singleton hu₁_ne]
  have hR₁_le : ∀ s ∈ { s : ℝ | ∃ u ∈ E₁, u ≠ 0 ∧
      s = G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 }, s ≤ 0 := by
    rintro _ ⟨u, huE, -, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp huE
    rw [schrodingerForm_zero_eq_norm_deriv_sq, ContinuousLinearMap.map_smul, hderiv1, smul_zero,
      norm_zero, zero_pow two_ne_zero, zero_div]
  have hsSup_le : sSup { s : ℝ | ∃ u ∈ E₁, u ≠ 0 ∧
      s = G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } ≤ 0 :=
    csSup_le ⟨_, u₁, Submodule.subset_span (mem_singleton u₁), hu₁_ne, rfl⟩ hR₁_le
  have hle : G.schrodingerEigval ∅ 0 0 0 ≤ 0 := by
    rw [schrodingerEigval_def]
    exact (csInf_le (bddBelow_courantFischer_set G ∅ 0 0 0) ⟨E₁, hfin_E₁, rfl⟩).trans hsSup_le
  exact le_antisymm hle hge

/-- Concrete Kirchhoff witness: on `segmentGraph L hL` (`L > 0`), the free Kirchhoff ground
eigenvalue (`D = ∅`, `α = 0`, `q = 0`) equals `0`. -/
theorem segmentGraph_schrodingerEigval_zero_eq_zero (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).schrodingerEigval ∅ 0 0 0 = 0 :=
  (segmentGraph L hL).schrodingerEigval_empty_zero_zero

/-- Concrete constant-potential witness: on `segmentGraph L hL` (`L > 0`), the ground Kirchhoff
eigenvalue for the constant potential `constGraphL2 c` equals `c`. -/
theorem segmentGraph_schrodingerEigval_constGraphL2_zero_eq (L : ℝ) (hL : 0 < L) (c : ℝ) :
    (segmentGraph L hL).schrodingerEigval ∅ 0 ((segmentGraph L hL).constGraphL2 c) 0 = c := by
  have h := (segmentGraph L hL).schrodingerEigval_add_const ∅ 0 0 c 0
  rw [zero_add, segmentGraph_schrodingerEigval_zero_eq_zero, zero_add] at h
  exact h

/-- Sharpness of `D = ∅`: on `segmentGraph L hL` (`L > 0`), imposing a Dirichlet condition at
vertex `false` makes the ground eigenvalue strictly positive. -/
theorem segmentGraph_dirichlet_schrodingerEigval_zero_pos (L : ℝ) (hL : 0 < L) :
    0 < (segmentGraph L hL).schrodingerEigval {false} 0 0 0 := by
  let G := segmentGraph L hL
  obtain ⟨basis, eigvec, -, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis {false} 0 0
  have hnorm1 : ‖FormDomain.toL2 (eigvec 0)‖ = 1 := by
    rw [hJ 0]
    exact basis.orthonormal.1 0
  have hform := heig 0 (eigvec 0)
  rw [schrodingerForm_zero_eq_norm_deriv_sq, real_inner_self_eq_norm_sq, hnorm1, one_pow,
    mul_one] at hform
  have hnonneg : 0 ≤ G.schrodingerEigval {false} 0 0 0 := by
    rw [← hform]
    exact sq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro h0
  have hderiv0 : FormDomain.toDerivL2 (eigvec 0) = 0 := by
    have hsq : ‖FormDomain.toDerivL2 (eigvec 0)‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hedge0 (x : ℝ) (hx : x ∈ Icc 0 (G.edgeLen ())) :
      FormDomain.edgeRep (eigvec 0) () x = 0 := by
    have h0mem : (0 : ℝ) ∈ Icc 0 (G.edgeLen ()) := left_mem_Icc.mpr (G.edgeLen_nonneg ())
    have hlip := FormDomain.abs_edgeRep_sub_le (eigvec 0) () hx h0mem
    have hd0 : ‖FormDomain.toDerivL2 (eigvec 0) ()‖ = 0 := by
      rw [hderiv0]
      simp
    rw [hd0, mul_zero] at hlip
    have hat0 : FormDomain.edgeRep (eigvec 0) () 0 = 0 := by
      rw [FormDomain.edgeRep_at_zero]
      exact FormDomain.vertexVal_eq_zero_of_mem (eigvec 0) (mem_singleton false)
    rw [hat0, sub_zero] at hlip
    exact abs_nonpos_iff.mp hlip
  have htoL2_zero : FormDomain.toL2 (eigvec 0) = 0 := by
    ext e
    cases e
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep (eigvec 0) (),
      ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen ())))] with x hx hxIoo h0x
    rw [hx, hedge0 x (Ioo_subset_Icc_self hxIoo)]
    exact h0x.symm
  rw [htoL2_zero, norm_zero] at hnorm1
  norm_num at hnorm1

/-- Bundled nontrivial spectral witnesses on `segmentGraph 1 zero_lt_one`:
1. `Nontrivial (segmentGraph 1 zero_lt_one).FormDomain ∅`.
2. Free Kirchhoff ground eigenvalue equals `0`.
3. Constant-potential shift `constGraphL2 c` yields ground eigenvalue `c`.
4. Dirichlet condition `D = {false}` forces strictly positive ground eigenvalue. -/
private theorem exists_segmentGraph_schrodinger_witnesses (c : ℝ) :
    let G := segmentGraph 1 zero_lt_one
    Nontrivial (G.FormDomain ∅) ∧
      G.schrodingerEigval ∅ 0 0 0 = 0 ∧
      G.schrodingerEigval ∅ 0 (G.constGraphL2 c) 0 = c ∧
      0 < G.schrodingerEigval {false} 0 0 0 := by
  let G := segmentGraph 1 zero_lt_one
  have hnt : Nontrivial (G.FormDomain ∅) := by
    obtain ⟨⟨u, -, -, hu⟩, -⟩ := exists_segmentGraph_formDomain_witnesses
    refine ⟨⟨⟨u.val, G.formDomainSubmodule_antitone
        (empty_subset _) u.property⟩, 0, fun h0 ↦ hu ?_⟩⟩
    have hu1 : u.val = 0 := congrArg Subtype.val h0
    have hu0 : u = 0 := Subtype.ext hu1
    rw [hu0, map_zero]
  exact ⟨hnt, segmentGraph_schrodingerEigval_zero_eq_zero 1 zero_lt_one,
    segmentGraph_schrodingerEigval_constGraphL2_zero_eq 1 zero_lt_one c,
    segmentGraph_dirichlet_schrodingerEigval_zero_pos 1 zero_lt_one⟩

end Stability

end MetricGraph
