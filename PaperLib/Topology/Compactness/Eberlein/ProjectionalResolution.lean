module

public import PaperLib.Topology.Compactness.Eberlein.NormOneProjection
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Projectional Resolutions of the Identity on Weakly Compactly Generated Spaces

This module constructs the Amir–Lindenstrauss transfinite projectional resolution of the identity
(PRI) on weakly compactly generated (WCG) real Banach spaces of uncountable density in an arbitrary
universe $u$. Given a real Banach space $E$, a weakly compact subset $K \subseteq E$ containing $0$
with $\overline{\mathrm{span}_{\mathbb{R}}(K)} = E$, an uncountable cardinal $\kappa > \aleph_0$,
and a norm-dense subset $S \subseteq E$ with $\#S \le \kappa$, transfinite recursion along the
initial ordinal $\mu = \kappa.\mathrm{ord}$ produces a commuting family of norm-$1$ projections
$(P_\alpha)_{\alpha \le \mu}$ preserving $K$, starting at $P_0 = 0$, ending at
$P_\mu = \mathrm{id}_E$, having dense subsets $D_\alpha \subseteq \mathrm{range}\,P_\alpha$ of
cardinality at most $\max(\aleph_0, |\alpha|)$, and satisfying $P_\beta x \to P_\alpha x$ in norm
along $\beta < \alpha$ at every limit ordinal $\alpha \le \mu$.

## Main declarations

- `WeakSpace.exists_pri_of_wcg`: existence of a projectional resolution of the identity on a WCG
  real Banach space of density at most $\kappa > \aleph_0$.
- `WeakSpace.finTwo_closedBall_exists_pri`: non-vacuous PRI witness on `Fin 2 → ℝ` at cardinal
  $\kappa = \mathrm{succ}\,\aleph_0$.

## Source correspondence

- `WeakSpace.exists_pri_of_wcg`.
- `WeakSpace.finTwo_closedBall_exists_pri`.
- Literature: D. Amir and J. Lindenstrauss, *The structure of weakly compact sets in Banach
  spaces*, Ann. of Math. (2) **88** (1968), 35–46.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Cardinal Filter Metric Set Topology

namespace WeakSpace

universe u

/-! ### Transfinite successor, limit, and continuity steps -/

private lemma isClosed_range_of_idempotent {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E →L[ℝ] E} (hPP : P.comp P = P) :
    IsClosed (Set.range P) := by
  have hker : Set.range P =
      (LinearMap.ker (ContinuousLinearMap.id ℝ E - P).toLinearMap : Set E) := by
    ext y
    simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨z, hz⟩ ↦ by rw [← hz]; exact (DFunLike.congr_fun hPP z).symm,
      fun hy ↦ ⟨y, hy.symm⟩⟩
  rw [hker]
  exact (ContinuousLinearMap.id ℝ E - P).isClosed_ker

private lemma pri_succ_step {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K))
    (hspan : closure (Submodule.span ℝ K : Set E) = Set.univ)
    (β : Ordinal.{u}) (Pβ : E →L[ℝ] E) (Dβ : Set E) (xβ : E)
    (hDβ_dense : Set.range Pβ ⊆ closure Dβ)
    (hDβ_card : #Dβ ≤ max Cardinal.aleph0 β.card) :
    ∃ P' : E →L[ℝ] E, ∃ D' : Set E,
      P'.comp P' = P' ∧ ‖P'‖ ≤ 1 ∧ P' '' K ⊆ K ∧ xβ ∈ Set.range P' ∧
      P'.comp Pβ = Pβ ∧ Pβ.comp P' = Pβ ∧
      D' ⊆ Set.range P' ∧ Set.range P' ⊆ closure D' ∧
      #D' ≤ max Cardinal.aleph0 (Order.succ β).card := by
  classical
  let lam : Cardinal.{u} := max Cardinal.aleph0 (Order.succ β).card
  have hlam : Cardinal.aleph0 ≤ lam := le_max_left _ _
  have hβ_card : β.card ≤ (Order.succ β).card := Ordinal.card_le_card (Order.le_succ β)
  have hDβ_lam : #Dβ ≤ lam := hDβ_card.trans (max_le_max_left _ hβ_card)
  let A₀ : Set E := Dβ ∪ {xβ}
  have hA₀ : #A₀ ≤ lam :=
    ((Cardinal.mk_union_le _ _).trans
      (add_le_add hDβ_lam (by simpa using Cardinal.one_le_aleph0.trans hlam))).trans_eq
      (Cardinal.add_eq_self hlam)
  let normDual : E → StrongDual ℝ E := fun a ↦ Classical.choose (exists_dual_vector'' ℝ a)
  let B₀ : Set (StrongDual ℝ E) := Set.range fun d : ↥Dβ ↦ (normDual d.val).comp Pβ
  have hB₀ : #B₀ ≤ lam := Cardinal.mk_range_le.trans hDβ_lam
  obtain ⟨P', hP'P', hP'norm, hA₀sub, hB₀fix, hP'K, D', hD'sub, hD'dense, hD'card⟩ :=
    exists_norm_one_proj_of_isCompact hK hspan hlam hA₀ hB₀
  refine ⟨P', D', hP'P', hP'norm, hP'K, hA₀sub (Or.inr rfl), ?_, ?_, hD'sub, hD'dense, hD'card⟩
  · ext u
    have hclosed_range : IsClosed (Set.range P') := isClosed_range_of_idempotent hP'P'
    have hrange_sub : Set.range Pβ ⊆ Set.range P' :=
      hDβ_dense.trans (closure_minimal (Set.subset_union_left.trans hA₀sub) hclosed_range)
    obtain ⟨v, hv⟩ := hrange_sub ⟨u, rfl⟩
    have hv' := DFunLike.congr_fun hP'P' v
    change P' (P' v) = P' v at hv'
    rw [hv] at hv'
    exact hv'
  · ext u
    let w : E := Pβ (P' u) - Pβ u
    have hw_range : w ∈ Set.range Pβ := ⟨P' u - u, by simp [w]⟩
    have hw_cl : w ∈ closure Dβ := hDβ_dense hw_range
    have hw_eval : ∀ d ∈ Dβ, normDual d w = 0 := fun d hd ↦ by
      have hfix := hB₀fix ((normDual d).comp Pβ) ⟨⟨d, hd⟩, rfl⟩
      have hval := DFunLike.congr_fun hfix u
      change normDual d (Pβ (P' u)) = normDual d (Pβ u) at hval
      simp [w, hval]
    have hnorm_zero : ‖w‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨d, hdDβ, hdw⟩ := Metric.mem_closure_iff.mp hw_cl (‖w‖ / 2) (half_pos hpos)
      have hnd_norm : ‖normDual d‖ ≤ 1 := (Classical.choose_spec (exists_dual_vector'' ℝ d)).1
      have hnd_apply : normDual d d = ‖d‖ := (Classical.choose_spec (exists_dual_vector'' ℝ d)).2
      have hd_le : ‖d‖ ≤ ‖d - w‖ := by
        calc ‖d‖ = normDual d d := hnd_apply.symm
          _ = normDual d (d - w) := by rw [map_sub, hw_eval d hdDβ, sub_zero]
          _ ≤ ‖normDual d (d - w)‖ := Real.le_norm_self _
          _ ≤ ‖normDual d‖ * ‖d - w‖ := (normDual d).le_opNorm _
          _ ≤ 1 * ‖d - w‖ := by gcongr
          _ = ‖d - w‖ := one_mul _
      rw [dist_eq_norm] at hdw
      have h1 : ‖w‖ ≤ ‖w - d‖ + ‖d‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - d) d
      rw [norm_sub_rev d w] at hd_le
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)

private lemma pri_limit_step {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K))
    (hspan : closure (Submodule.span ℝ K : Set E) = Set.univ)
    {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    (Pβ : Set.Iio α → (E →L[ℝ] E)) (Dβ : Set.Iio α → Set E)
    (hPnorm : ∀ β, ‖Pβ β‖ ≤ 1)
    (hPK : ∀ β, Pβ β '' K ⊆ K)
    (hcomm : ∀ β γ : Set.Iio α, γ ≤ β →
      (Pβ β).comp (Pβ γ) = Pβ γ ∧ (Pβ γ).comp (Pβ β) = Pβ γ)
    (hDsub : ∀ β, Dβ β ⊆ Set.range (Pβ β))
    (hDdense : ∀ β, Set.range (Pβ β) ⊆ closure (Dβ β))
    (hDcard : ∀ β, #(Dβ β) ≤ max Cardinal.aleph0 β.val.card) :
    ∃ P' : E →L[ℝ] E,
      P'.comp P' = P' ∧ ‖P'‖ ≤ 1 ∧ P' '' K ⊆ K ∧
      (∀ β : Set.Iio α, P'.comp (Pβ β) = Pβ β ∧ (Pβ β).comp P' = Pβ β) ∧
      (⋃ β : Set.Iio α, Dβ β) ⊆ Set.range P' ∧
      Set.range P' ⊆ closure (⋃ β : Set.Iio α, Dβ β) ∧
      #(⋃ β : Set.Iio α, Dβ β) ≤ max Cardinal.aleph0 α.card := by
  classical
  let β₀ : Set.Iio α := ⟨0, hα.pos⟩
  have hne : Nonempty (Set.Iio α) := ⟨β₀⟩
  let M₀ : Submodule ℝ E := ⨆ β : Set.Iio α, LinearMap.range (Pβ β).toLinearMap
  let M : Submodule ℝ E := M₀.topologicalClosure
  let N : Submodule ℝ E := ⨅ β : Set.Iio α, LinearMap.ker (Pβ β).toLinearMap
  have hdir : Directed (· ≤ ·) (fun β : Set.Iio α ↦ LinearMap.range (Pβ β).toLinearMap) :=
    fun β₁ β₂ ↦ ⟨max β₁ β₂,
      fun _ ⟨u, hu⟩ ↦ ⟨Pβ β₁ u, by
        simpa [← hu] using DFunLike.congr_fun (hcomm (max β₁ β₂) β₁ (le_max_left _ _)).1 u⟩,
      fun _ ⟨u, hu⟩ ↦ ⟨Pβ β₂ u, by
        simpa [← hu] using DFunLike.congr_fun (hcomm (max β₁ β₂) β₂ (le_max_right _ _)).1 u⟩⟩
  have hM_closed : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  have hN_closed : IsClosed (N : Set E) := by
    rw [Submodule.coe_iInf]; exact isClosed_iInter fun β ↦ (Pβ β).isClosed_ker
  have hnorm_le : ∀ m ∈ M, ∀ z ∈ N, ‖m‖ ≤ ‖m + z‖ := fun m hm z hz ↦ by
    have hM₀_bound : (M₀ : Set E) ⊆ {u : E | ‖u‖ ≤ ‖u + z‖} := fun u hu ↦ by
      rw [Submodule.coe_iSup_of_directed _ hdir, Set.mem_iUnion] at hu
      obtain ⟨β, ⟨v, hv⟩⟩ := hu
      have hPβu : Pβ β u = u := by
        simpa [← hv] using DFunLike.congr_fun (hcomm β β le_rfl).1 v
      have hPβz : Pβ β z = 0 := by simpa using (Submodule.mem_iInf _).mp hz β
      calc ‖u‖ = ‖Pβ β (u + z)‖ := by rw [map_add, hPβu, hPβz, add_zero]
        _ ≤ ‖Pβ β‖ * ‖u + z‖ := (Pβ β).le_opNorm _
        _ ≤ 1 * ‖u + z‖ := by gcongr; exact hPnorm β
        _ = ‖u + z‖ := one_mul _
    exact closure_minimal hM₀_bound
      (isClosed_le continuous_norm (continuous_id.add continuous_const).norm) hm
  have hK_cov : ∀ x ∈ K, ∃ y ∈ K, y ∈ M ∧ x - y ∈ N := fun x hxK ↦ by
    let s : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' (K ∩ (M : Set E))
    let g : Set.Iio α → WeakSpace ℝ E := fun β ↦ toWeakSpace ℝ E (Pβ β x)
    have hg_mem : Filter.map g Filter.atTop ≤ Filter.principal s := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      filter_upwards with β
      exact ⟨Pβ β x, ⟨hPK β ⟨x, hxK, rfl⟩, Submodule.le_topologicalClosure _
        (le_iSup (fun γ : Set.Iio α ↦ LinearMap.range (Pβ γ).toLinearMap) β ⟨x, rfl⟩)⟩, rfl⟩
    obtain ⟨_, ⟨y, ⟨hyK, hyM⟩, rfl⟩, hw_cl⟩ :=
      (isCompact_toWeakSpace_inter_closed_submodule hK M hM_closed).exists_clusterPt hg_mem
    refine ⟨y, hyK, hyM, (Submodule.mem_iInf _).mpr fun γ ↦ ?_⟩
    have heq_dual : ∀ φ : StrongDual ℝ E, φ (Pβ γ y) = φ (Pβ γ x) := fun φ ↦ by
      let ψ : WeakSpace ℝ E → ℝ := fun u ↦ φ (Pβ γ ((toWeakSpace ℝ E).symm u))
      have hψ_cont : Continuous ψ :=
        LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (φ.comp (Pβ γ))
      have hev : (ψ ∘ g) =ᶠ[Filter.atTop] fun _ ↦ φ (Pβ γ x) := by
        filter_upwards [Filter.eventually_ge_atTop γ] with β hγβ
        have hcomp := DFunLike.congr_fun (hcomm β γ hγβ).2 x
        change Pβ γ (Pβ β x) = Pβ γ x at hcomp; simp [ψ, g, hcomp]
      have hcl_const : ClusterPt (ψ (toWeakSpace ℝ E y)) (𝓝 (φ (Pβ γ x))) :=
        ((MapClusterPt.continuousAt_comp hψ_cont.continuousAt hw_cl).congrFun hev).clusterPt.mono
          tendsto_const_nhds
      simpa [ψ] using eq_of_nhds_neBot hcl_const
    obtain ⟨φ, -, hφ⟩ := exists_dual_vector'' ℝ (Pβ γ y - Pβ γ x)
    have hzero : Pβ γ y - Pβ γ x = 0 := norm_eq_zero.mp (by simpa [heq_dual φ] using hφ.symm)
    simpa [map_sub, sub_eq_zero] using (sub_eq_zero.mp hzero).symm
  obtain ⟨P', hP'P', hP'norm, hP'range, hP'ker, hP'K⟩ :=
    exists_norm_one_proj_of_norm_le_add hspan M N hM_closed hN_closed hnorm_le hK_cov
  let D' : Set E := ⋃ β : Set.Iio α, Dβ β
  have hD'sub : D' ⊆ Set.range P' := Set.iUnion_subset fun β ↦ (hDsub β).trans fun _ ⟨u, hu⟩ ↦
    hP'range.symm ▸ Submodule.le_topologicalClosure _
      (le_iSup (fun γ : Set.Iio α ↦ LinearMap.range (Pβ γ).toLinearMap) β ⟨u, hu⟩)
  have hD'dense : Set.range P' ⊆ closure D' := by
    rw [hP'range]
    refine closure_minimal ?_ isClosed_closure
    change (M₀ : Set E) ⊆ closure D'
    dsimp only [M₀]
    rw [Submodule.coe_iSup_of_directed _ hdir]
    exact Set.iUnion_subset fun β ↦ (hDdense β).trans (closure_mono (Set.subset_iUnion Dβ β))
  have hD'card : #D' ≤ max Cardinal.aleph0 α.card := by
    have hD'_eq : D' = ⋃ i : α.ToType, Dβ i.toOrd := by
      ext y; simp only [D', Set.mem_iUnion]
      exact ⟨fun ⟨β, hβ⟩ ↦ ⟨Ordinal.ToType.mk β, by simpa using hβ⟩,
        fun ⟨i, hi⟩ ↦ ⟨i.toOrd, hi⟩⟩
    rw [hD'_eq]
    refine (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' ?_ (ciSup_le' fun i ↦ ?_)).trans_eq
      (Cardinal.mul_eq_self (le_max_left _ _)))
    · rw [Cardinal.mk_toType]; exact le_max_right _ _
    · exact (hDcard i.toOrd).trans (max_le_max_left _ (Ordinal.card_le_card i.toOrd.property.le))
  refine ⟨P', hP'P', hP'norm, hP'K, fun β ↦ ⟨?_, ?_⟩, hD'sub, hD'dense, hD'card⟩
  · ext u
    obtain ⟨v, hv⟩ := show Pβ β u ∈ Set.range P' from hP'range.symm ▸
      Submodule.le_topologicalClosure _
        (le_iSup (fun γ : Set.Iio α ↦ LinearMap.range (Pβ γ).toLinearMap) β ⟨u, rfl⟩)
    have hv' := DFunLike.congr_fun hP'P' v
    change P' (P' v) = P' v at hv'; rw [hv] at hv'; exact hv'
  · ext u
    have hker : u - P' u ∈ N := by
      rw [← hP'ker]; simp [LinearMap.mem_ker, ← ContinuousLinearMap.comp_apply, hP'P']
    have hβ : Pβ β (u - P' u) = 0 := by simpa using (Submodule.mem_iInf _).mp hker β
    exact (sub_eq_zero.mp (by simpa [map_sub] using hβ)).symm

private lemma pri_tendsto_of_isSuccLimit {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    (Pβ : Set.Iio α → (E →L[ℝ] E)) (Pα : E →L[ℝ] E)
    (hPnorm : ∀ β, ‖Pβ β‖ ≤ 1)
    (hcomm_sub : ∀ β γ : Set.Iio α, γ ≤ β → (Pβ β).comp (Pβ γ) = Pβ γ)
    (hcomm_top : ∀ β : Set.Iio α, (Pβ β).comp Pα = Pβ β)
    (hrange_sub : Set.range Pα ⊆ closure (⋃ β : Set.Iio α, Set.range (Pβ β))) (x : E) :
    Tendsto (fun β : Set.Iio α ↦ Pβ β x) atTop (𝓝 (Pα x)) := by
  have : Nonempty (Set.Iio α) := ⟨⟨0, hα.pos⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm, hdist⟩ := Metric.mem_closure_iff.mp (hrange_sub ⟨x, rfl⟩) (ε / 2) (half_pos hε)
  obtain ⟨γ, u, hu⟩ := Set.mem_iUnion.mp hm
  refine ⟨γ, fun β hγβ ↦ ?_⟩
  have hPβm : Pβ β m = m := hu ▸ DFunLike.congr_fun (hcomm_sub β γ hγβ) u
  have hPβx : Pβ β (Pα x) = Pβ β x := DFunLike.congr_fun (hcomm_top β) x
  rw [dist_eq_norm] at hdist ⊢
  calc ‖Pβ β x - Pα x‖
      = ‖Pβ β (Pα x - m) + (m - Pα x)‖ := by congr 1; rw [map_sub, hPβx, hPβm]; abel
    _ ≤ ‖Pβ β (Pα x - m)‖ + ‖m - Pα x‖ := norm_add_le _ _
    _ ≤ 1 * ‖Pα x - m‖ + ‖Pα x - m‖ := by
        rw [norm_sub_rev m (Pα x)]
        exact add_le_add ((Pβ β).le_of_opNorm_le (hPnorm β) (Pα x - m)) le_rfl
    _ < ε := by linarith

/-! ### Projectional resolution of the identity -/

/-- **Projectional Resolution of the Identity (PRI)** (Amir–Lindenstrauss): for any real Banach
space $E$, weakly compact subset $K \subseteq E$ with $0 \in K$ and
$\overline{\mathrm{span}_{\mathbb{R}}(K)} = E$, uncountable cardinal $\kappa > \aleph_0$, and
norm-dense subset $S \subseteq E$ of cardinality at most $\kappa$, there exists a transfinite
family of norm-$1$ projections $P_\alpha : E \to E$ ($\alpha \le \kappa.\mathrm{ord}$) preserving
$K$, starting at $P_0 = 0$, ending at $P_{\kappa.\mathrm{ord}} = \mathrm{id}_E$, commuting via
$P_\alpha \circ P_\beta = P_\beta = P_\beta \circ P_\alpha$ for $\beta \le \alpha$, with dense
subsets $D_\alpha \subseteq \mathrm{range}\,P_\alpha$ of cardinality at most
$\max(\aleph_0, |\alpha|)$, and norm-continuous at every limit ordinal
$\alpha \le \kappa.\mathrm{ord}$. -/
theorem exists_pri_of_wcg {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) (h0K : (0 : E) ∈ K)
    (hspan : closure (Submodule.span ℝ K : Set E) = Set.univ)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) {S : Set E} (hS : Dense S)
    (hScard : #S ≤ κ) :
    ∃ (P : {α : Ordinal.{u} // α ≤ κ.ord} → (E →L[ℝ] E))
      (D : {α : Ordinal.{u} // α ≤ κ.ord} → Set E),
      P ⟨0, bot_le⟩ = 0 ∧
      P ⟨κ.ord, le_rfl⟩ = ContinuousLinearMap.id ℝ E ∧
      (∀ α, ‖P α‖ ≤ 1) ∧
      (∀ α, (P α).comp (P α) = P α) ∧
      (∀ α, P α '' K ⊆ K) ∧
      (∀ {α β}, β ≤ α → (P α).comp (P β) = P β ∧ (P β).comp (P α) = P β) ∧
      (∀ α, D α ⊆ Set.range (P α) ∧ Set.range (P α) ⊆ closure (D α) ∧
        #(D α) ≤ max Cardinal.aleph0 α.val.card) ∧
      (∀ (α : {α : Ordinal.{u} // α ≤ κ.ord}), Order.IsSuccLimit α.val →
        ∀ x : E, Tendsto (fun β : Set.Iio α.val ↦ P ⟨β.val, β.property.le.trans α.property⟩ x)
          atTop (𝓝 (P α x))) := by
  classical
  let μ : Ordinal.{u} := κ.ord
  have hμ_lim : Order.IsSuccLimit μ := Cardinal.isSuccLimit_ord hκ.le
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact Set.empty_ne_univ (by simpa [h] using hS.closure_eq)
  have hx_ex : ∃ x : μ.ToType → E, Set.range x = S := by
    have : Nonempty ↥S := hS_ne.to_subtype
    have hle : #↥S ≤ #μ.ToType := by rw [Cardinal.mk_toType, Cardinal.card_ord]; exact hScard
    rw [Cardinal.le_def] at hle
    obtain ⟨f⟩ := hle
    refine ⟨Subtype.val ∘ Function.invFun f, ?_⟩
    rw [Set.range_comp, (Function.invFun_surjective f.injective).range_eq, Set.image_univ,
      Subtype.range_coe]
  obtain ⟨x, hx_range⟩ := hx_ex
  let RawState := (E →L[ℝ] E) × Set E
  let nxt : ∀ α : Ordinal.{u}, (∀ γ < α, RawState) → RawState := fun α rec ↦
    if hα : α ≤ μ then
      if h0 : α = 0 then (0, {(0 : E)})
      else if hs : ∃ β, α = Order.succ β then
        let β := Classical.choose hs
        have hβα : β < α := (Classical.choose_spec hs) ▸ Order.lt_succ β
        have hβμ : β < μ := hβα.trans_le hα
        let stβ := rec β hβα
        if hgood : stβ.1.comp stβ.1 = stβ.1 ∧ stβ.2 ⊆ Set.range stβ.1 ∧
            Set.range stβ.1 ⊆ closure stβ.2 ∧ #stβ.2 ≤ max Cardinal.aleph0 β.card then
          let hstep := pri_succ_step hK hspan β stβ.1 stβ.2
            (x (Ordinal.ToType.mk ⟨β, hβμ⟩)) hgood.2.2.1 hgood.2.2.2
          (Classical.choose hstep, Classical.choose (Classical.choose_spec hstep))
        else (0, {(0 : E)})
      else
        have hlim : Order.IsSuccLimit α := by
          rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | hsucc | hlim
          · exact (h0 rfl).elim
          · obtain ⟨β, hβ⟩ := Set.mem_range.mp hsucc; exact (hs ⟨β, hβ.symm⟩).elim
          · exact hlim
        if hgood :
            (∀ γ : Set.Iio α, ‖(rec γ.val γ.property).1‖ ≤ 1) ∧
            (∀ γ : Set.Iio α, (rec γ.val γ.property).1 '' K ⊆ K) ∧
            (∀ γ δ : Set.Iio α, δ ≤ γ →
              (rec γ.val γ.property).1.comp (rec δ.val δ.property).1 = (rec δ.val δ.property).1 ∧
              (rec δ.val δ.property).1.comp (rec γ.val γ.property).1 = (rec δ.val δ.property).1) ∧
            (∀ γ : Set.Iio α, (rec γ.val γ.property).2 ⊆ Set.range (rec γ.val γ.property).1) ∧
            (∀ γ : Set.Iio α,
              Set.range (rec γ.val γ.property).1 ⊆ closure (rec γ.val γ.property).2) ∧
            (∀ γ : Set.Iio α, #(rec γ.val γ.property).2 ≤ max Cardinal.aleph0 γ.val.card) then
          let hstep := pri_limit_step hK hspan hlim
            (fun γ : Set.Iio α ↦ (rec γ.val γ.property).1)
            (fun γ : Set.Iio α ↦ (rec γ.val γ.property).2)
            hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2.1 hgood.2.2.2.2.1 hgood.2.2.2.2.2
          (Classical.choose hstep, ⋃ γ : Set.Iio α, (rec γ.val γ.property).2)
        else (0, {(0 : E)})
    else (0, {(0 : E)})
  let seq : Ordinal.{u} → RawState := wellFounded_lt.fix nxt
  have hinv : ∀ α : Ordinal.{u}, α ≤ μ →
      ‖(seq α).1‖ ≤ 1 ∧ (seq α).1.comp (seq α).1 = (seq α).1 ∧ (seq α).1 '' K ⊆ K ∧
      (seq α).2 ⊆ Set.range (seq α).1 ∧ Set.range (seq α).1 ⊆ closure (seq α).2 ∧
      #(seq α).2 ≤ max Cardinal.aleph0 α.card ∧
      (∀ γ ≤ α, (seq α).1.comp (seq γ).1 = (seq γ).1 ∧ (seq γ).1.comp (seq α).1 = (seq γ).1) ∧
      (Order.IsSuccLimit α →
        Set.range (seq α).1 ⊆ closure (⋃ γ : Set.Iio α, Set.range (seq γ.val).1)) ∧
      (∀ (β : Ordinal.{u}) (hβ : β < μ), α = Order.succ β →
        x (Ordinal.ToType.mk ⟨β, hβ⟩) ∈ Set.range (seq α).1) := by
    intro α hα
    refine @WellFounded.induction Ordinal.{u} (· < ·) wellFounded_lt
      (fun α ↦ α ≤ μ →
        ‖(seq α).1‖ ≤ 1 ∧ (seq α).1.comp (seq α).1 = (seq α).1 ∧ (seq α).1 '' K ⊆ K ∧
        (seq α).2 ⊆ Set.range (seq α).1 ∧ Set.range (seq α).1 ⊆ closure (seq α).2 ∧
        #(seq α).2 ≤ max Cardinal.aleph0 α.card ∧
        (∀ γ ≤ α, (seq α).1.comp (seq γ).1 = (seq γ).1 ∧
          (seq γ).1.comp (seq α).1 = (seq γ).1) ∧
        (Order.IsSuccLimit α →
          Set.range (seq α).1 ⊆ closure (⋃ γ : Set.Iio α, Set.range (seq γ.val).1)) ∧
        (∀ (β : Ordinal.{u}) (hβ : β < μ), α = Order.succ β →
          x (Ordinal.ToType.mk ⟨β, hβ⟩) ∈ Set.range (seq α).1))
      α (fun α ih hα ↦ ?_) hα
    have hseq : seq α = nxt α (fun γ _ ↦ seq γ) := WellFounded.fix_eq wellFounded_lt nxt α
    rw [hseq]; dsimp only [nxt]; rw [dite_eq_left hα]
    by_cases h0 : α = 0
    · subst h0; rw [dite_eq_left rfl]
      refine ⟨by simp, by simp, fun _ ⟨_, _, h⟩ ↦ h ▸ h0K, by simp, by simp,
        by simp [Cardinal.one_le_aleph0], fun γ hγ ↦ ?_, fun hlim ↦ (hlim.ne_zero rfl).elim,
        fun β _ h ↦ (Order.succ_ne_bot β h.symm).elim⟩
      obtain rfl : γ = 0 := le_antisymm hγ bot_le
      rw [hseq]; dsimp only [nxt]; rw [dite_eq_left hα, dite_eq_left rfl]; simp
    · rw [dite_eq_right h0]
      by_cases hs : ∃ β, α = Order.succ β
      · rw [dite_eq_left hs]
        let β := Classical.choose hs
        have hαβ : α = Order.succ β := Classical.choose_spec hs
        have hβα : β < α := hαβ ▸ Order.lt_succ β
        have ihβ := ih β hβα (hβα.le.trans hα)
        have hgood : (seq β).1.comp (seq β).1 = (seq β).1 ∧
            (seq β).2 ⊆ Set.range (seq β).1 ∧ Set.range (seq β).1 ⊆ closure (seq β).2 ∧
            #(seq β).2 ≤ max Cardinal.aleph0 β.card :=
          ⟨ihβ.2.1, ihβ.2.2.2.1, ihβ.2.2.2.2.1, ihβ.2.2.2.2.2.1⟩
        rw [dite_eq_left hgood]
        let hstep := pri_succ_step hK hspan β (seq β).1 (seq β).2
          (x (Ordinal.ToType.mk ⟨β, hβα.trans_le hα⟩)) hgood.2.2.1 hgood.2.2.2
        obtain ⟨hP'P', hP'norm, hP'K, hxβ, hcommL, hcommR, hD'sub, hD'dense, hD'card⟩ :=
          Classical.choose_spec (Classical.choose_spec hstep)
        refine ⟨hP'norm, hP'P', hP'K, hD'sub, hD'dense,
          hD'card.trans_eq (by rw [congrArg Ordinal.card hαβ]), fun γ hγ ↦ ?_,
          fun hlim ↦ ((hαβ ▸ hlim.succ_lt (hαβ ▸ Order.lt_succ β)).false).elim,
          fun β' hβ' hαβ' ↦ ?_⟩
        · rcases eq_or_lt_of_le hγ with rfl | hγα
          · rw [hseq]; dsimp only [nxt]
            rw [dite_eq_left hα, dite_eq_right h0, dite_eq_left hs, dite_eq_left hgood]
            exact ⟨hP'P', hP'P'⟩
          · have ihγ := ihβ.2.2.2.2.2.2.1 γ (Order.lt_succ_iff.mp (hαβ ▸ hγα))
            refine ⟨?_, ?_⟩
            · calc (Classical.choose hstep).comp (seq γ).1
                  = (Classical.choose hstep).comp ((seq β).1.comp (seq γ).1) := by rw [ihγ.1]
                _ = ((Classical.choose hstep).comp (seq β).1).comp (seq γ).1 := by
                    rw [ContinuousLinearMap.comp_assoc]
                _ = (seq γ).1 := by rw [hcommL, ihγ.1]
            · calc (seq γ).1.comp (Classical.choose hstep)
                  = ((seq γ).1.comp (seq β).1).comp (Classical.choose hstep) := by rw [ihγ.2]
                _ = (seq γ).1.comp ((seq β).1.comp (Classical.choose hstep)) := by
                    rw [ContinuousLinearMap.comp_assoc]
                _ = (seq γ).1 := by rw [hcommR, ihγ.2]
        · obtain rfl : β' = β := Order.succ_injective (hαβ'.symm.trans hαβ)
          exact hxβ
      · rw [dite_eq_right hs]
        have hlim : Order.IsSuccLimit α := by
          rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | hsucc | hlim
          · exact (h0 rfl).elim
          · obtain ⟨β, hβ⟩ := Set.mem_range.mp hsucc; exact (hs ⟨β, hβ.symm⟩).elim
          · exact hlim
        have hgood :
            (∀ γ : Set.Iio α, ‖(seq γ.val).1‖ ≤ 1) ∧
            (∀ γ : Set.Iio α, (seq γ.val).1 '' K ⊆ K) ∧
            (∀ γ δ : Set.Iio α, δ ≤ γ →
              (seq γ.val).1.comp (seq δ.val).1 = (seq δ.val).1 ∧
              (seq δ.val).1.comp (seq γ.val).1 = (seq δ.val).1) ∧
            (∀ γ : Set.Iio α, (seq γ.val).2 ⊆ Set.range (seq γ.val).1) ∧
            (∀ γ : Set.Iio α, Set.range (seq γ.val).1 ⊆ closure (seq γ.val).2) ∧
            (∀ γ : Set.Iio α, #(seq γ.val).2 ≤ max Cardinal.aleph0 γ.val.card) :=
          ⟨fun γ ↦ (ih γ.val γ.property (γ.property.le.trans hα)).1,
           fun γ ↦ (ih γ.val γ.property (γ.property.le.trans hα)).2.2.1,
           fun γ δ hδγ ↦ (ih γ.val γ.property (γ.property.le.trans hα)).2.2.2.2.2.2.1 δ.val hδγ,
           fun γ ↦ (ih γ.val γ.property (γ.property.le.trans hα)).2.2.2.1,
           fun γ ↦ (ih γ.val γ.property (γ.property.le.trans hα)).2.2.2.2.1,
           fun γ ↦ (ih γ.val γ.property (γ.property.le.trans hα)).2.2.2.2.2.1⟩
        rw [dite_eq_left hgood]
        let hstep := pri_limit_step hK hspan hlim
          (fun γ : Set.Iio α ↦ (seq γ.val).1) (fun γ : Set.Iio α ↦ (seq γ.val).2)
          hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2.1 hgood.2.2.2.2.1 hgood.2.2.2.2.2
        have hsp := Classical.choose_spec hstep
        refine ⟨hsp.2.1, hsp.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2,
          fun γ hγ ↦ ?_, fun _ ↦ hsp.2.2.2.2.2.1.trans (closure_mono (Set.iUnion_subset fun γ ↦
            (hgood.2.2.2.1 γ).trans
              (Set.subset_iUnion (fun δ : Set.Iio α ↦ Set.range (seq δ.val).1) γ))),
          fun β _ h ↦ (hs ⟨β, h⟩).elim⟩
        rcases eq_or_lt_of_le hγ with rfl | hγα
        · rw [hseq]; dsimp only [nxt]
          rw [dite_eq_left hα, dite_eq_right h0, dite_eq_right hs, dite_eq_left hgood]
          exact ⟨hsp.1, hsp.1⟩
        · exact hsp.2.2.2.1 ⟨γ, hγα⟩
  let P : {α : Ordinal.{u} // α ≤ μ} → (E →L[ℝ] E) := fun α ↦ (seq α.val).1
  let D : {α : Ordinal.{u} // α ≤ μ} → Set E := fun α ↦ (seq α.val).2
  refine ⟨P, D, ?_, ?_, fun α ↦ (hinv α.val α.property).1, fun α ↦ (hinv α.val α.property).2.1,
    fun α ↦ (hinv α.val α.property).2.2.1,
    fun {α β} hβα ↦ (hinv α.val α.property).2.2.2.2.2.2.1 β.val hβα,
    fun α ↦ ⟨(hinv α.val α.property).2.2.2.1, (hinv α.val α.property).2.2.2.2.1,
      (hinv α.val α.property).2.2.2.2.2.1⟩,
    fun α hα_lim u ↦ ?_⟩
  · change (seq 0).1 = 0
    rw [show seq 0 = nxt 0 (fun γ _ ↦ seq γ) from WellFounded.fix_eq wellFounded_lt nxt 0]
    dsimp only [nxt]
    rw [dite_eq_left (show (0 : Ordinal.{u}) ≤ μ from bot_le), dite_eq_left rfl]
  · have hS_sub : S ⊆ Set.range (P ⟨μ, le_rfl⟩) := by
      rw [← hx_range]
      rintro _ ⟨i, rfl⟩
      have hsucc_lt : Order.succ i.toOrd.val < μ := hμ_lim.succ_lt i.toOrd.property
      have hx_mem : x i ∈ Set.range (P ⟨Order.succ i.toOrd.val, hsucc_lt.le⟩) := by
        simpa [P, Ordinal.ToType.mk.apply_symm_apply] using
          (hinv _ hsucc_lt.le).2.2.2.2.2.2.2.2 i.toOrd.val i.toOrd.property rfl
      obtain ⟨v, hv⟩ := hx_mem
      have hcomp := (hinv μ le_rfl).2.2.2.2.2.2.1 (Order.succ i.toOrd.val) hsucc_lt.le
      exact ⟨P ⟨Order.succ i.toOrd.val, hsucc_lt.le⟩ v,
        (DFunLike.congr_fun hcomp.1 v).trans hv⟩
    have huniv : Set.range (P ⟨μ, le_rfl⟩) = Set.univ := eq_univ_iff_forall.mpr fun y ↦
      closure_minimal hS_sub (isClosed_range_of_idempotent (hinv μ le_rfl).2.1)
        (hS.closure_eq.symm ▸ Set.mem_univ y)
    ext u
    obtain ⟨v, hv⟩ := show u ∈ Set.range (P ⟨μ, le_rfl⟩) from huniv ▸ Set.mem_univ u
    have hv' := DFunLike.congr_fun (hinv μ le_rfl).2.1 v
    change P ⟨μ, le_rfl⟩ (P ⟨μ, le_rfl⟩ v) = P ⟨μ, le_rfl⟩ v at hv'
    rw [hv] at hv'; exact hv'
  · exact pri_tendsto_of_isSuccLimit hα_lim
      (fun β : Set.Iio α.val ↦ P ⟨β.val, β.property.le.trans α.property⟩)
      (P α) (fun β ↦ (hinv β.val (β.property.le.trans α.property)).1)
      (fun β γ hγβ ↦ ((hinv β.val (β.property.le.trans α.property)).2.2.2.2.2.2.1 γ.val hγβ).1)
      (fun β ↦ ((hinv α.val α.property).2.2.2.2.2.2.1 β.val β.property.le).2)
      ((hinv α.val α.property).2.2.2.2.2.2.2.1 hα_lim) u

/-- Finite-dimensional PRI witness on `Fin 2 → ℝ`: the closed unit ball admits an uncountable
cardinal $\kappa > \aleph_0$, a norm-dense subset $S$ with $\#S \le \kappa$, and a transfinite
projectional resolution of the identity from $0$ to $\mathrm{id}$. -/
theorem finTwo_closedBall_exists_pri :
    ∃ (κ : Cardinal) (S : Set (Fin 2 → ℝ))
      (P : {α : Ordinal // α ≤ κ.ord} → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))),
      Cardinal.aleph0 < κ ∧ Dense S ∧ #S ≤ κ ∧
      P ⟨0, bot_le⟩ = 0 ∧
      P ⟨κ.ord, le_rfl⟩ = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) ∧
      (∀ α, ‖P α‖ ≤ 1) ∧
      (∀ α, (P α).comp (P α) = P α) ∧
      (∀ α, P α '' Metric.closedBall (0 : Fin 2 → ℝ) 1 ⊆
        Metric.closedBall (0 : Fin 2 → ℝ) 1) := by
  have hw := finTwo_closedBall_isCompact_and_wcg
  obtain ⟨S, hScnt, hSdense⟩ := TopologicalSpace.exists_countable_dense (Fin 2 → ℝ)
  have hScard : #S ≤ Order.succ Cardinal.aleph0 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hScnt).trans (Order.le_succ _)
  obtain ⟨P, _, hP0, hPμ, hPnorm, hPP, hPK, _, _, _⟩ :=
    exists_pri_of_wcg hw.1 hw.2.1 hw.2.2 (Order.lt_succ Cardinal.aleph0) hSdense hScard
  exact ⟨Order.succ Cardinal.aleph0, S, P, Order.lt_succ Cardinal.aleph0, hSdense, hScard,
    hP0, hPμ, hPnorm, hPP, hPK⟩

end WeakSpace
