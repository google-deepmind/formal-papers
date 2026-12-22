module

public import PaperLib.Topology.Compactness.Eberlein.ProjectionalResolution
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# The Amir–Lindenstrauss Embedding Theorem

This module proves the Amir–Lindenstrauss theorem (1968): every weakly compactly generated (WCG)
real Banach space admits a contractive injective continuous linear operator into
$C_0(\Gamma, \mathbb{R})$ for a discrete space $\Gamma$ in the same universe, and every compact
subset of a real Banach space in the weak topology embeds homeomorphically into
$\{f: T \to \mathbb{R} \mid f \to 0 \text{ along cofinite}\}$ equipped with the pointwise
topology.

The proof proceeds by well-founded induction on the density cardinal $\kappa$ of the WCG space:
- For $\kappa \le \aleph_0$, `TauCeti.exists_seq_dual_injOn_of_isSeparable` yields countably many
  separating functionals weighted by $2^{-(n+1)}$ into $C_0(\mathbb{N}, \mathbb{R})$.
- For $\kappa > \aleph_0$, the projectional resolution of the identity from
  `WeakSpace.exists_pri_of_wcg` decomposes $E$ into complemented subspaces
  $(P_{\alpha+1} - P_\alpha)(E)$ of strictly smaller density; assembling the inductive embeddings
  on $\Gamma = \Sigma_\alpha \Gamma_\alpha$ preserves $c_0$-decay via norm continuity at limit
  ordinals and injectivity via transfinite induction.

## Main declarations

- `WeakSpace.exists_continuousLinearMap_injective_zeroAtInfty_of_wcg`: injective contractive
  continuous linear map from a WCG real Banach space into $C_0(\Gamma, \mathbb{R})$.
- `WeakSpace.exists_continuousLinearMap_injective_zeroAtInfty_of_isCompact`: injective contractive
  continuous linear map from the closed linear span of a weakly compact set into
  $C_0(\Gamma, \mathbb{R})$.
- `WeakSpace.exists_isEmbedding_zeroAtInfty_pointwise_of_isCompact`: topological embedding of any
  compact subset of `WeakSpace ℝ E` into $\{f: T \to \mathbb{R} \mid f \to 0 \text{ at }\infty\}$
  with the pointwise topology.
- `WeakSpace.isCompact_insert_zero_range_single_one`,
  `WeakSpace.zeroAtInfty_nat_wcg_witness`,
  `WeakSpace.zeroAtInfty_uncountable_pri_witness`: positive infinite-dimensional separable and
  non-separable witnesses on $C_0(I, \mathbb{R})$.

## Source correspondence

-
  `WeakSpace.exists_continuousLinearMap_injective_zeroAtInfty_of_wcg`,
  `WeakSpace.exists_continuousLinearMap_injective_zeroAtInfty_of_isCompact`,
  `WeakSpace.exists_isEmbedding_zeroAtInfty_pointwise_of_isCompact`.
-
  `WeakSpace.isCompact_insert_zero_range_single_one`,
  `WeakSpace.zeroAtInfty_nat_wcg_witness`,
  `WeakSpace.zeroAtInfty_uncountable_pri_witness`.
- Literature: D. Amir and J. Lindenstrauss, *The structure of weakly compact sets in Banach
  spaces*, Ann. of Math. (2) **88** (1968), 35–46.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Cardinal Filter Metric Ordinal Set Topology
open scoped ZeroAtInfty

namespace WeakSpace

universe u

/-! ### Ordinal extraction and subspace weak-topology helpers -/

private lemma exists_strictMono_mem_of_infinite_ordinal {μ : Ordinal.{u}}
    {S : Set (Set.Iio μ)} (hS : S.Infinite) :
    ∃ σ : ℕ → Set.Iio μ, StrictMono σ ∧ ∀ n, σ n ∈ S := by
  classical
  have hrec : ∀ {S₀ : Set (Set.Iio μ)}, S₀.Infinite → (∀ α ∈ S₀, (S₀ ∩ Set.Iic α).Finite) →
      ∃ σ : ℕ → Set.Iio μ, StrictMono σ ∧ ∀ n, σ n ∈ S₀ := by
    intro S₀ hS₀inf hS₀fin
    have hstep : ∀ α ∈ S₀, ∃ β ∈ S₀, α < β := fun α hα ↦ by
      by_contra hnone; push Not at hnone
      exact hS₀inf ((hS₀fin α hα).subset fun γ hγ ↦ ⟨hγ, hnone γ hγ⟩)
    let f : ↥S₀ → ↥S₀ := fun α ↦
      ⟨Classical.choose (hstep α.val α.property),
        (Classical.choose_spec (hstep α.val α.property)).1⟩
    let a₀ : ↥S₀ := ⟨hS₀inf.nonempty.some, hS₀inf.nonempty.some_mem⟩
    let σ₀ : ℕ → ↥S₀ := Nat.rec a₀ (fun _ prev ↦ f prev)
    exact ⟨fun n ↦ (σ₀ n).val,
      strictMono_nat_of_lt_succ fun n ↦
        (Classical.choose_spec (hstep (σ₀ n).val (σ₀ n).property)).2,
      fun n ↦ (σ₀ n).property⟩
  let T : Set (Set.Iio μ) := {α ∈ S | (S ∩ Set.Iio α).Infinite}
  by_cases hT : T.Nonempty
  · let αstar : Set.Iio μ := wellFounded_lt.min T hT
    have hS'inf : (S ∩ Set.Iio αstar).Infinite := (wellFounded_lt.min_mem T hT).2
    have hS'fin : ∀ α ∈ S ∩ Set.Iio αstar, ((S ∩ Set.Iio αstar) ∩ Set.Iic α).Finite := by
      intro α ⟨hαS, hαlt⟩
      have hα_notT : α ∉ T := fun hαT ↦ wellFounded_lt.not_lt_min T hαT hαlt
      have hIio_fin : (S ∩ Set.Iio α).Finite := by_contra fun hinf ↦ hα_notT ⟨hαS, hinf⟩
      refine (hIio_fin.insert α).subset fun γ ⟨⟨hγS, _⟩, hγle⟩ ↦ ?_
      rcases (Set.mem_Iic.mp hγle).eq_or_lt with rfl | hγlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hγS, hγlt⟩
    obtain ⟨σ, hσmono, hσmem⟩ := hrec hS'inf hS'fin
    exact ⟨σ, hσmono, fun n ↦ (hσmem n).1⟩
  · have hSfin : ∀ α ∈ S, (S ∩ Set.Iic α).Finite := fun α hαS ↦ by
      have hIio_fin : (S ∩ Set.Iio α).Finite := by_contra fun hinf ↦ hT ⟨α, hαS, hinf⟩
      refine (hIio_fin.insert α).subset fun γ ⟨hγS, hγle⟩ ↦ ?_
      rcases (Set.mem_Iic.mp hγle).eq_or_lt with rfl | hγlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hγS, hγlt⟩
    exact hrec hS hSfin

private lemma isEmbedding_toWeakSpace_subtype {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Submodule ℝ E) :
    Topology.IsEmbedding (fun w : WeakSpace ℝ F ↦
      toWeakSpace ℝ E (F.subtype ((toWeakSpace ℝ F).symm w))) := by
  let ι : WeakSpace ℝ F → WeakSpace ℝ E := fun w ↦
    toWeakSpace ℝ E (F.subtype ((toWeakSpace ℝ F).symm w))
  have hcont : Continuous ι := WeakBilin.continuous_of_continuous_eval _ fun g ↦
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ F) (g.comp F.subtypeL)
  have hinj : Function.Injective ι := fun _ _ h ↦
    (toWeakSpace ℝ F).symm.injective (Subtype.ext ((toWeakSpace ℝ E).injective h))
  have hinjF : Function.Injective (WeakSpace.pairing ℝ F) := fun x y h ↦ by
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ)
      (show (toWeakSpace ℝ F).symm x ≠ (toWeakSpace ℝ F).symm y from
        fun h' ↦ hne ((toWeakSpace ℝ F).symm.injective h'))
    exact hf (DFunLike.congr_fun h f)
  let φF : WeakSpace ℝ F → (StrongDual ℝ F → ℝ) := fun w f ↦ WeakSpace.pairing ℝ F w f
  have hφF : Topology.IsEmbedding φF :=
    LinearMap.IsWeak.isEmbedding (B := WeakSpace.pairing ℝ F) hinjF
  have hle_ind : TopologicalSpace.induced ι inferInstance ≤
      (inferInstance : TopologicalSpace (WeakSpace ℝ F)) := by
    rw [hφF.isInducing.eq_induced]
    refine (@continuous_iff_le_induced (WeakSpace ℝ F) (StrongDual ℝ F → ℝ) φF
      (TopologicalSpace.induced ι inferInstance) inferInstance).mp ?_
    refine (@continuous_pi_iff (WeakSpace ℝ F) (StrongDual ℝ F) (fun _ ↦ ℝ)
      (TopologicalSpace.induced ι inferInstance) (fun _ ↦ inferInstance) φF).mpr fun f ↦ ?_
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq F f
    have heq : (fun w : WeakSpace ℝ F ↦ φF w f) =
        (fun u : WeakSpace ℝ E ↦ (topDualPairing ℝ E).flip u g) ∘ ι := by
      ext w; exact (hg ((toWeakSpace ℝ F).symm w)).symm
    change @Continuous (WeakSpace ℝ F) ℝ (TopologicalSpace.induced ι inferInstance) inferInstance
      (fun w ↦ φF w f)
    rw [heq]
    exact @Continuous.comp (WeakSpace ℝ F) (WeakSpace ℝ E) ℝ
      (TopologicalSpace.induced ι inferInstance) inferInstance inferInstance _ _
      (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) g) continuous_induced_dom
  exact ⟨⟨le_antisymm (continuous_iff_le_induced.mp hcont) hle_ind⟩, hinj⟩

/-! ### Induction on density cardinal -/

private def AmirLindenstraussAux (κ : Cardinal.{u}) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Set E), IsCompact (toWeakSpace ℝ E '' K) → (0 : E) ∈ K →
    closure (Submodule.span ℝ K : Set E) = Set.univ →
    ∀ (S : Set E), Dense S → #S ≤ κ →
    ∃ (Γ : Type u) (_ : TopologicalSpace Γ), DiscreteTopology Γ ∧
      ∃ T : E →L[ℝ] C₀(Γ, ℝ), ‖T‖ ≤ 1 ∧ Function.Injective T

private lemma amirLindenstrauss_base_countable {κ : Cardinal.{u}} (hκ : κ ≤ Cardinal.aleph0) :
    AmirLindenstraussAux.{u} κ := by
  intro E _ _ _ K _ _ _ S hS hScard
  have hS_count : S.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hScard.trans hκ)
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set E) :=
    hS.closure_eq ▸ hS_count.isSeparable.closure
  obtain ⟨f, hf_norm, hf_inj⟩ := hsep.exists_seq_dual_injOn ℝ
  let : TopologicalSpace (ULift.{u} ℕ) := ⊥
  let hdisc : DiscreteTopology (ULift.{u} ℕ) := discreteTopology_bot (ULift.{u} ℕ)
  let coeff : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hcoeff_pos (n : ℕ) : 0 < coeff n := by positivity
  have hcoeff_le_one (n : ℕ) : coeff n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have htend (x : E) : Tendsto (fun n : ULift.{u} ℕ ↦ coeff n.down * f n.down x)
      cofinite (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ coeff n * f n x) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      refine squeeze_zero_norm (a := fun n : ℕ ↦ coeff n * ‖x‖) (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hcoeff_pos n)]
        gcongr
        calc |f n x| = ‖f n x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f n‖ * ‖x‖ := (f n).le_opNorm x
          _ ≤ 1 * ‖x‖ := by gcongr; exact hf_norm n
          _ = ‖x‖ := one_mul _
      · have hp : Tendsto coeff atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        simpa using hp.mul_const ‖x‖
    exact hnat.comp Equiv.ulift.injective.tendsto_cofinite
  let T₀ : E →ₗ[ℝ] C₀(ULift.{u} ℕ, ℝ) :=
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete
        (fun n ↦ coeff n.down * f n.down x) (htend x)
      map_add' := fun x y ↦ by
        ext n
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_add, mul_add,
          FunLike.coe_add, Pi.add_apply]
      map_smul' := fun r x ↦ by
        ext n
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, map_smul, smul_eq_mul,
          RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply]
        ring }
  have hbound : ∀ x : E, ‖T₀ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)]
    intro n
    simp only [T₀, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
      Real.norm_eq_abs, abs_mul, abs_of_pos (hcoeff_pos n.down)]
    calc coeff n.down * |f n.down x|
        ≤ 1 * (‖f n.down‖ * ‖x‖) := mul_le_mul (hcoeff_le_one n.down)
          ((f n.down).le_opNorm x) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖x‖) := by gcongr; exact hf_norm n.down
      _ = ‖x‖ := by ring
  let T : E →L[ℝ] C₀(ULift.{u} ℕ, ℝ) := T₀.mkContinuous 1 hbound
  have hT_apply (z : E) (n : ℕ) : T z (ULift.up n) = coeff n * f n z :=
    congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete
      (fun m : ULift.{u} ℕ ↦ coeff m.down * f m.down z) (htend z)) (ULift.up n)
  refine ⟨ULift.{u} ℕ, inferInstance, hdisc, T,
    LinearMap.mkContinuous_norm_le T₀ zero_le_one hbound, ?_⟩
  intro x y hxy
  apply hf_inj (Set.mem_univ x) (Set.mem_univ y)
  ext n
  have hn := congrArg (fun g : C₀(ULift.{u} ℕ, ℝ) ↦ g (ULift.up n)) hxy
  rw [hT_apply, hT_apply] at hn
  exact mul_left_cancel₀ (hcoeff_pos n).ne' hn

private lemma amirLindenstrauss_fiber_step {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) (h0K : (0 : E) ∈ K)
    (hspan : closure (Submodule.span ℝ K : Set E) = Set.univ)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) (hμ_lim : Order.IsSuccLimit κ.ord)
    (P : {α : Ordinal.{u} // α ≤ κ.ord} → (E →L[ℝ] E))
    (D : {α : Ordinal.{u} // α ≤ κ.ord} → Set E)
    (hPP : ∀ α, (P α).comp (P α) = P α)
    (hcomm : ∀ {α β}, β ≤ α → (P α).comp (P β) = P β ∧ (P β).comp (P α) = P β)
    (hDprops : ∀ α, D α ⊆ Set.range (P α) ∧ Set.range (P α) ⊆ closure (D α) ∧
      #(D α) ≤ max Cardinal.aleph0 α.val.card)
    (ih : ∀ lam < κ, AmirLindenstraussAux.{u} lam) (i : κ.ord.ToType) :
    let Q := P ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩ -
      P ⟨i.toOrd.val, i.toOrd.property.le⟩
    ∃ (Γ : Type u) (_ : TopologicalSpace Γ), DiscreteTopology Γ ∧
      ∃ T : LinearMap.range Q.toLinearMap →L[ℝ] C₀(Γ, ℝ), ‖T‖ ≤ 1 ∧ Function.Injective T := by
  let p₁ := P ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩
  let p₀ := P ⟨i.toOrd.val, i.toOrd.property.le⟩
  let Q := p₁ - p₀
  have hp1 : p₁.comp p₁ = p₁ := hPP _
  have hp0 : p₀.comp p₀ = p₀ := hPP _
  have h10 : p₁.comp p₀ = p₀ := (hcomm (Order.le_succ i.toOrd.val)).1
  have h01 : p₀.comp p₁ = p₀ := (hcomm (Order.le_succ i.toOrd.val)).2
  have hQQ : Q.comp Q = Q := by
    ext x
    change (p₁ - p₀) ((p₁ - p₀) x) = (p₁ - p₀) x
    simp only [sub_apply, map_sub, ← ContinuousLinearMap.comp_apply, hp1, h10, h01, hp0]
    abel
  let E_sub : Submodule ℝ E := LinearMap.range Q.toLinearMap
  have hE_closed : IsClosed (E_sub : Set E) := by
    have hker : Set.range Q =
        (LinearMap.ker (ContinuousLinearMap.id ℝ E - Q).toLinearMap : Set E) := by
      ext y
      simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
      exact ⟨fun ⟨z, hz⟩ ↦ by rw [← hz]; exact (DFunLike.congr_fun hQQ z).symm,
        fun hy ↦ ⟨y, hy.symm⟩⟩
    change IsClosed (Set.range Q)
    rw [hker]
    exact (ContinuousLinearMap.id ℝ E - Q).isClosed_ker
  have : CompleteSpace E_sub := hE_closed.completeSpace_coe
  let q : E →L[ℝ] E_sub := Q.codRestrict E_sub fun x ↦ ⟨x, rfl⟩
  have hq_self (y : E_sub) : q y.val = y := by
    obtain ⟨u, hu⟩ := y.property
    apply Subtype.ext
    have hcomp : Q y.val = y.val := by
      rw [← hu]; exact DFunLike.congr_fun hQQ u
    exact hcomp
  let Ki : Set E_sub := q '' K
  have hKi_compact : IsCompact (toWeakSpace ℝ E_sub '' Ki) := by
    let f_w : WeakSpace ℝ E → WeakSpace ℝ E_sub := fun w ↦
      toWeakSpace ℝ E_sub (q ((toWeakSpace ℝ E).symm w))
    have hf_w : Continuous f_w := WeakBilin.continuous_of_continuous_eval _ fun φ ↦
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (φ.comp q)
    have himg : f_w '' (toWeakSpace ℝ E '' K) = toWeakSpace ℝ E_sub '' Ki := by
      ext w
      simp only [f_w, Ki, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩; exact ⟨q x, ⟨x, hxK, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℝ E x, ⟨x, hxK, rfl⟩, rfl⟩
    rw [← himg]
    exact hK.image hf_w
  have h0Ki : (0 : E_sub) ∈ Ki := ⟨0, h0K, map_zero q⟩
  have hKi_span : closure (Submodule.span ℝ Ki : Set E_sub) = Set.univ := by
    rw [eq_univ_iff_forall]
    intro y
    have hy_cl : y.val ∈ closure (Submodule.span ℝ K : Set E) := hspan.symm ▸ Set.mem_univ y.val
    rw [← hq_self y]
    have himg_cl : q y.val ∈ closure (q '' (Submodule.span ℝ K : Set E)) :=
      image_closure_subset_closure_image q.continuous ⟨y.val, hy_cl, rfl⟩
    have hmap_span : q '' (Submodule.span ℝ K : Set E) = (Submodule.span ℝ Ki : Set E_sub) := by
      change q.toLinearMap '' (Submodule.span ℝ K : Set E) = _
      rw [← Submodule.map_coe q.toLinearMap (Submodule.span ℝ K), Submodule.map_span]
      rfl
    rwa [hmap_span] at himg_cl
  let Si : Set E_sub := q '' D ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩
  have hSi_dense : Dense Si := fun y ↦ by
    have hy_range : y.val ∈ Set.range p₁ := by
      obtain ⟨u, hu⟩ := y.property
      refine ⟨Q u, ?_⟩
      rw [← hu]
      change p₁ (p₁ u - p₀ u) = p₁ u - p₀ u
      rw [map_sub, ← ContinuousLinearMap.comp_apply, hp1, ← ContinuousLinearMap.comp_apply, h10]
    have hy_cl : y.val ∈
        closure (D ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩) :=
      (hDprops ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩).2.1 hy_range
    rw [← hq_self y]
    exact image_closure_subset_closure_image q.continuous ⟨y.val, hy_cl, rfl⟩
  let lam_i : Cardinal.{u} := max Cardinal.aleph0 (Order.succ i.toOrd.val).card
  have hlam_lt : lam_i < κ := by
    refine max_lt hκ ?_
    rw [← Cardinal.lt_ord]
    exact hμ_lim.succ_lt i.toOrd.property
  have hSi_card : #Si ≤ lam_i :=
    Cardinal.mk_image_le.trans
      (hDprops ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩).2.2
  exact ih lam_i hlam_lt E_sub Ki hKi_compact h0Ki hKi_span Si hSi_dense hSi_card

private lemma amirLindenstrauss_assemble_tendsto {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Ordinal.{u}}
    (hμ_lim : Order.IsSuccLimit μ) (P : {α : Ordinal.{u} // α ≤ μ} → (E →L[ℝ] E))
    (hlim : ∀ (α : {α : Ordinal.{u} // α ≤ μ}), Order.IsSuccLimit α.val →
      ∀ x : E, Tendsto (fun β : Set.Iio α.val ↦ P ⟨β.val, β.property.le.trans α.property⟩ x)
        atTop (𝓝 (P α x)))
    (Γi : μ.ToType → Type u) [∀ i, TopologicalSpace (Γi i)] [∀ i, DiscreteTopology (Γi i)]
    (Q : μ.ToType → (E →L[ℝ] E))
    (hQ_def : ∀ i, Q i = P ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩ -
      P ⟨i.toOrd.val, i.toOrd.property.le⟩)
    (q : ∀ i : μ.ToType, E →L[ℝ] LinearMap.range (Q i).toLinearMap)
    (hq_def : ∀ i x, (q i x : E) = Q i x)
    (Ti : ∀ i : μ.ToType, LinearMap.range (Q i).toLinearMap →L[ℝ] C₀(Γi i, ℝ))
    (hTi_norm : ∀ i, ‖Ti i‖ ≤ 1) (x : E) :
    Tendsto (fun p : Σ i : μ.ToType, Γi i ↦ (1 / 2 : ℝ) * Ti p.1 (q p.1 x) p.2)
      cofinite (𝓝 0) := by
  let Γ := Σ i : μ.ToType, Γi i
  let Tfn : Γ → ℝ := fun p ↦ (1 / 2 : ℝ) * Ti p.1 (q p.1 x) p.2
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  rw [Filter.eventually_cofinite]
  by_contra hinf
  let Bad : Set Γ := {p : Γ | ¬‖Tfn p‖ < ε}
  have hBad_inf : Bad.Infinite := hinf
  have hslice_fin : ∀ i : μ.ToType, {γ : Γi i | ¬‖Tfn ⟨i, γ⟩‖ < ε}.Finite := fun i ↦ by
    have ht := Filter.eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp
      (ZeroAtInftyContinuousMap.tendsto_cofinite (Ti i (q i x))) (2 * ε) (by positivity))
    refine ht.subset fun γ hγ ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt, Real.norm_eq_abs] at hγ ⊢
    have heq : |Tfn ⟨i, γ⟩| = (1 / 2 : ℝ) * |Ti i (q i x) γ| := by simp [Tfn, abs_mul]
    linarith
  let Sbad : Set (Set.Iio μ) :=
    {α : Set.Iio μ | ∃ γ : Γi (Ordinal.ToType.mk α), ¬‖Tfn ⟨Ordinal.ToType.mk α, γ⟩‖ < ε}
  have hSbad_inf : Sbad.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hbad_sub : Bad ⊆ ⋃ α ∈ Sbad,
        (fun γ : Γi (Ordinal.ToType.mk α) ↦ (⟨Ordinal.ToType.mk α, γ⟩ : Γ)) ''
          {γ : Γi (Ordinal.ToType.mk α) | ¬‖Tfn ⟨Ordinal.ToType.mk α, γ⟩‖ < ε} := by
      intro p hp
      obtain ⟨i, γ⟩ := p
      obtain ⟨α, rfl⟩ := Ordinal.ToType.mk.surjective i
      have hp' : ¬‖Tfn ⟨Ordinal.ToType.mk α, γ⟩‖ < ε := Set.mem_ofPred_eq.mp hp
      exact Set.mem_iUnion₂.mpr ⟨α, ⟨γ, hp'⟩, γ, hp', rfl⟩
    exact hBad_inf ((hfin.biUnion fun α _ ↦
      (hslice_fin (Ordinal.ToType.mk α)).image _).subset hbad_sub)
  obtain ⟨σ, hσmono, hσmem⟩ := exists_strictMono_mem_of_infinite_ordinal hSbad_inf
  let δ : Ordinal.{u} := ⨆ n : ℕ, Order.succ (σ n).val
  have hδ_le : δ ≤ μ := Ordinal.iSup_le fun n ↦ (hμ_lim.succ_lt (σ n).property).le
  have hδ_lim : Order.IsSuccLimit δ := by
    have hne0 : δ ≠ 0 :=
      ((bot_le.trans_lt (Order.lt_succ (σ 0).val)).trans_le
        (le_ciSup Ordinal.bddAbove_of_small 0)).ne'
    refine Ordinal.isSuccLimit_iff.mpr ⟨hne0, Order.isSuccPrelimit_iff_succ_lt.mpr fun η hη ↦ ?_⟩
    rw [Ordinal.lt_iSup_iff] at hη
    obtain ⟨k, hk⟩ := hη
    exact ((Order.succ_le_succ (Order.lt_succ_iff.mp hk)).trans_lt
      (Order.succ_lt_succ (show (σ k).val < (σ (k + 1)).val from
        hσmono (Nat.lt_succ_self k)))).trans_le (le_ciSup Ordinal.bddAbove_of_small (k + 1))
  have : Nonempty (Set.Iio δ) := ⟨⟨0, hδ_lim.pos⟩⟩
  have hcont_δ := hlim ⟨δ, hδ_le⟩ hδ_lim x
  rw [Metric.tendsto_atTop] at hcont_δ
  obtain ⟨β₀, hβ₀⟩ := hcont_δ (ε / 2) (half_pos hε)
  have hβ₀_lt : β₀.val < δ := β₀.property
  rw [Ordinal.lt_iSup_iff] at hβ₀_lt
  obtain ⟨n, hn⟩ := hβ₀_lt
  have hn1_lt : (σ (n + 1)).val < δ :=
    (Order.lt_succ _).trans_le (le_ciSup Ordinal.bddAbove_of_small (n + 1))
  have hsn1_lt : Order.succ (σ (n + 1)).val < δ :=
    (Order.succ_lt_succ (show (σ (n + 1)).val < (σ (n + 2)).val from
      hσmono (Nat.lt_succ_self (n + 1)))).trans_le
      (le_ciSup Ordinal.bddAbove_of_small (n + 2))
  have hle1 : β₀ ≤ ⟨(σ (n + 1)).val, hn1_lt⟩ :=
    hn.le.trans (Order.succ_le_of_lt (hσmono (Nat.lt_succ_self n)))
  have hd1 := hβ₀ ⟨(σ (n + 1)).val, hn1_lt⟩ hle1
  have hd2 := hβ₀ ⟨Order.succ (σ (n + 1)).val, hsn1_lt⟩
    (hle1.trans (Subtype.mk_le_mk.mpr (Order.le_succ _)))
  have hQ_small : ‖Q (Ordinal.ToType.mk (σ (n + 1))) x‖ < ε := by
    have hi_eq : (Ordinal.ToType.mk (σ (n + 1))).toOrd = σ (n + 1) :=
      Ordinal.ToType.mk.symm_apply_apply _
    have hq_eq : Q (Ordinal.ToType.mk (σ (n + 1))) x =
        P ⟨Order.succ (σ (n + 1)).val, (hμ_lim.succ_lt (σ (n + 1)).property).le⟩ x -
        P ⟨(σ (n + 1)).val, (σ (n + 1)).property.le⟩ x := by
      rw [hQ_def]; simp [hi_eq]
    rw [hq_eq, ← dist_eq_norm]
    calc dist (P ⟨Order.succ (σ (n + 1)).val, _⟩ x) (P ⟨(σ (n + 1)).val, _⟩ x)
        ≤ dist (P ⟨Order.succ (σ (n + 1)).val, _⟩ x) (P ⟨δ, hδ_le⟩ x) +
          dist (P ⟨δ, hδ_le⟩ x) (P ⟨(σ (n + 1)).val, _⟩ x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm (P ⟨δ, hδ_le⟩ x)]; exact add_lt_add hd2 hd1
      _ = ε := add_halves ε
  obtain ⟨γ, hγ⟩ := hσmem (n + 1)
  simp only [not_lt, Real.norm_eq_abs] at hγ
  let i := Ordinal.ToType.mk (σ (n + 1))
  have h1 : |Ti i (q i x) γ| ≤ ‖Ti i (q i x)‖ :=
    ZeroAtInftyContinuousMap.norm_coe_le_norm (Ti i (q i x)) γ
  have h2 : ‖Ti i (q i x)‖ ≤ 1 * ‖q i x‖ := (Ti i).le_of_opNorm_le (hTi_norm i) (q i x)
  have h3 : ‖q i x‖ = ‖Q i x‖ := (Submodule.norm_coe (q i x)).symm.trans (by rw [hq_def])
  have hγ_le : |Tfn ⟨i, γ⟩| ≤ (1 / 2 : ℝ) * ‖Q i x‖ := by
    rw [show Tfn ⟨i, γ⟩ = (1 / 2 : ℝ) * Ti i (q i x) γ from rfl, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    linarith
  linarith

private lemma amirLindenstrauss_assemble {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Ordinal.{u}}
    (hμ_lim : Order.IsSuccLimit μ)
    (P : {α : Ordinal.{u} // α ≤ μ} → (E →L[ℝ] E))
    (hP0 : P ⟨0, bot_le⟩ = 0)
    (hPμ : P ⟨μ, le_rfl⟩ = ContinuousLinearMap.id ℝ E)
    (hPnorm : ∀ α, ‖P α‖ ≤ 1)
    (hlim : ∀ (α : {α : Ordinal.{u} // α ≤ μ}), Order.IsSuccLimit α.val →
      ∀ x : E, Tendsto (fun β : Set.Iio α.val ↦ P ⟨β.val, β.property.le.trans α.property⟩ x)
        atTop (𝓝 (P α x)))
    (Γi : μ.ToType → Type u) [∀ i, TopologicalSpace (Γi i)] [∀ i, DiscreteTopology (Γi i)]
    (Ti : ∀ i : μ.ToType, (LinearMap.range ((P ⟨Order.succ i.toOrd.val,
      (hμ_lim.succ_lt i.toOrd.property).le⟩ -
      P ⟨i.toOrd.val, i.toOrd.property.le⟩).toLinearMap)) →L[ℝ]
      C₀(Γi i, ℝ))
    (hTi_norm : ∀ i, ‖Ti i‖ ≤ 1) (hTi_inj : ∀ i, Function.Injective (Ti i)) :
    ∃ (Γ : Type u) (_ : TopologicalSpace Γ), DiscreteTopology Γ ∧
      ∃ T : E →L[ℝ] C₀(Γ, ℝ), ‖T‖ ≤ 1 ∧ Function.Injective T := by
  let Q : μ.ToType → (E →L[ℝ] E) := fun i ↦
    P ⟨Order.succ i.toOrd.val, (hμ_lim.succ_lt i.toOrd.property).le⟩ -
      P ⟨i.toOrd.val, i.toOrd.property.le⟩
  have hQnorm (i : μ.ToType) : ‖Q i‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hPnorm _) (hPnorm _)).trans_eq (by norm_num))
  let q : ∀ i : μ.ToType, E →L[ℝ] LinearMap.range (Q i).toLinearMap := fun i ↦
    (Q i).codRestrict _ fun x ↦ ⟨x, rfl⟩
  let Γ : Type u := Σ i : μ.ToType, Γi i
  let Tfn : E → Γ → ℝ := fun x p ↦ (1 / 2 : ℝ) * Ti p.1 (q p.1 x) p.2
  have hTfn_le (x : E) (p : Γ) : |Tfn x p| ≤ ‖x‖ := by
    have h1 : |Ti p.1 (q p.1 x) p.2| ≤ ‖Ti p.1 (q p.1 x)‖ :=
      ZeroAtInftyContinuousMap.norm_coe_le_norm (Ti p.1 (q p.1 x)) p.2
    have h2 : ‖Ti p.1 (q p.1 x)‖ ≤ 1 * ‖q p.1 x‖ :=
      (Ti p.1).le_of_opNorm_le (hTi_norm p.1) (q p.1 x)
    have h3 : ‖q p.1 x‖ ≤ 2 * ‖x‖ := (Q p.1).le_of_opNorm_le (hQnorm p.1) x
    rw [show Tfn x p = (1 / 2 : ℝ) * Ti p.1 (q p.1 x) p.2 from rfl, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    linarith
  have hTfn_tend (x : E) : Tendsto (Tfn x) cofinite (𝓝 0) :=
    amirLindenstrauss_assemble_tendsto hμ_lim P hlim Γi Q (fun _ ↦ rfl) q (fun _ _ ↦ rfl)
      Ti hTi_norm x
  let T₀ : E →ₗ[ℝ] C₀(Γ, ℝ) :=
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (Tfn x) (hTfn_tend x)
      map_add' := fun x y ↦ by
        ext p
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, Tfn, map_add,
          FunLike.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun r x ↦ by
        ext p
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, Tfn, map_smul,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hbound : ∀ x : E, ‖T₀ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)]
    intro p
    simpa [T₀, Real.norm_eq_abs] using hTfn_le x p
  let T : E →L[ℝ] C₀(Γ, ℝ) := T₀.mkContinuous 1 hbound
  have hT_apply (z : E) (p : Γ) : T z p = Tfn z p :=
    congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete (Tfn z) (hTfn_tend z)) p
  refine ⟨Γ, inferInstance, inferInstance, T,
    LinearMap.mkContinuous_norm_le T₀ zero_le_one hbound, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hQ_zero : ∀ α : Set.Iio μ,
      P ⟨Order.succ α.val, (hμ_lim.succ_lt α.property).le⟩ x =
        P ⟨α.val, α.property.le⟩ x := fun α ↦ by
    let i := Ordinal.ToType.mk α
    have hi : Ti i (q i x) = 0 := by
      ext γ
      have hcoord := congrArg (fun g : C₀(Γ, ℝ) ↦ g ⟨i, γ⟩) hx
      rw [hT_apply, FunLike.coe_zero, Pi.zero_apply] at hcoord
      exact mul_eq_zero.mp hcoord |>.resolve_left (by norm_num)
    have hQi : Q i x = 0 := congrArg Subtype.val (hTi_inj i (hi.trans (map_zero (Ti i)).symm))
    have hi_eq : i.toOrd = α := Ordinal.ToType.mk.symm_apply_apply α
    change P ⟨Order.succ i.toOrd.val, _⟩ x - P ⟨i.toOrd.val, _⟩ x = 0 at hQi
    rw [hi_eq] at hQi; exact sub_eq_zero.mp hQi
  have hP_zero : ∀ α : Ordinal.{u}, ∀ hα : α ≤ μ, P ⟨α, hα⟩ x = 0 := by
    intro α hα
    refine @WellFounded.induction Ordinal.{u} (· < ·) wellFounded_lt
      (fun α ↦ ∀ hα : α ≤ μ, P ⟨α, hα⟩ x = 0) α (fun α ih hα ↦ ?_) hα
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | hsucc | hα_lim
    · exact congrArg (fun S : E →L[ℝ] E ↦ S x) hP0
    · obtain ⟨β, rfl⟩ := Set.mem_range.mp hsucc
      have hβ_lt : β < μ := (Order.lt_succ β).trans_le hα
      rw [hQ_zero ⟨β, hβ_lt⟩]; exact ih β (Order.lt_succ β) hβ_lt.le
    · have htend := hlim ⟨α, hα⟩ hα_lim x
      have hconst : Tendsto (fun β : Set.Iio α ↦ P ⟨β.val, β.property.le.trans hα⟩ x) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun β ↦ (ih β.val β.property (β.property.le.trans hα)).symm
      have : Nonempty (Set.Iio α) := ⟨⟨0, hα_lim.pos⟩⟩
      exact tendsto_nhds_unique htend hconst
  simpa [hPμ] using hP_zero μ le_rfl

private lemma amirLindenstrauss_inductive : ∀ κ : Cardinal.{u}, AmirLindenstraussAux.{u} κ := by
  intro κ
  refine @WellFounded.induction Cardinal.{u} (· < ·) wellFounded_lt
    (fun κ ↦ AmirLindenstraussAux.{u} κ) κ (fun κ ih ↦ ?_)
  by_cases hκ_le : κ ≤ Cardinal.aleph0
  · exact amirLindenstrauss_base_countable hκ_le
  have hκ : Cardinal.aleph0 < κ := lt_of_not_ge hκ_le
  intro E _ _ _ K hK h0K hspan S hS hScard
  obtain ⟨P, D, hP0, hPμ, hPnorm, hPP, _, hcomm, hDprops, hlim⟩ :=
    exists_pri_of_wcg hK h0K hspan hκ hS hScard
  have hμ_lim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.le
  choose Γi tΓi hdisc_i Ti hTi_norm hTi_inj using
    amirLindenstrauss_fiber_step hK h0K hspan hκ hμ_lim P D hPP hcomm hDprops ih
  let : ∀ i, TopologicalSpace (Γi i) := tΓi
  let : ∀ i, DiscreteTopology (Γi i) := hdisc_i
  exact amirLindenstrauss_assemble hμ_lim P hP0 hPμ hPnorm hlim Γi Ti hTi_norm hTi_inj

/-! ### Main Amir–Lindenstrauss embedding theorems -/

/-- **Amir–Lindenstrauss theorem (WCG form)**: every weakly compactly generated real Banach
space $E$ admits a contractive injective continuous linear operator into $C_0(\Gamma, \mathbb{R})$
for a discrete space $\Gamma$ in the same universe. -/
theorem exists_continuousLinearMap_injective_zeroAtInfty_of_wcg
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K))
    (hspan : closure (Submodule.span ℝ K : Set E) = Set.univ) :
    ∃ (Γ : Type u) (_ : TopologicalSpace Γ), DiscreteTopology Γ ∧
      ∃ T : E →L[ℝ] C₀(Γ, ℝ), ‖T‖ ≤ 1 ∧ Function.Injective T := by
  let K' : Set E := insert 0 K
  have hK' : IsCompact (toWeakSpace ℝ E '' K') := by
    rw [Set.image_insert_eq, map_zero]
    exact hK.insert 0
  have hspan' : closure (Submodule.span ℝ K' : Set E) = Set.univ := by
    rwa [Submodule.span_insert_zero]
  exact amirLindenstrauss_inductive #E E K' hK' (Set.mem_insert _ _) hspan'
    Set.univ dense_univ (by simp)

/-- **Amir–Lindenstrauss theorem (closed linear span of a weakly compact set)**: for any weakly
compact subset $K$ of a real Banach space $E$, the closed linear span
$\overline{\mathrm{span}_{\mathbb{R}}(K)}$ admits a contractive injective continuous linear
operator into $C_0(\Gamma, \mathbb{R})$ for a discrete space $\Gamma$ in the same universe. -/
theorem exists_continuousLinearMap_injective_zeroAtInfty_of_isCompact
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    ∃ (Γ : Type u) (_ : TopologicalSpace Γ), DiscreteTopology Γ ∧
      ∃ T : (Submodule.span ℝ K).topologicalClosure →L[ℝ] C₀(Γ, ℝ),
        ‖T‖ ≤ 1 ∧ Function.Injective T := by
  let F : Submodule ℝ E := (Submodule.span ℝ K).topologicalClosure
  have : CompleteSpace F := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let K₁ : Set F := F.subtype ⁻¹' K
  have hK₁_img : F.subtype '' K₁ = K :=
    Set.image_preimage_eq_iff.mpr fun x hx ↦
      ⟨⟨x, Submodule.le_topologicalClosure _ (Submodule.subset_span hx)⟩, rfl⟩
  have hK₁ : IsCompact (toWeakSpace ℝ F '' K₁) := by
    let ι : WeakSpace ℝ F → WeakSpace ℝ E := fun w ↦
      toWeakSpace ℝ E (F.subtype ((toWeakSpace ℝ F).symm w))
    have hι : Topology.IsEmbedding ι := isEmbedding_toWeakSpace_subtype F
    have himg : ι '' (toWeakSpace ℝ F '' K₁) = toWeakSpace ℝ E '' K := by
      rw [← hK₁_img]
      ext w
      simp only [ι, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨F.subtype y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℝ F y, ⟨y, hy, rfl⟩, rfl⟩
    rw [hι.isCompact_iff, himg]
    exact hK
  have hspan₁ : closure (Submodule.span ℝ K₁ : Set F) = Set.univ := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, eq_univ_iff_forall]
    intro y
    change (y : E) ∈ closure (F.subtype '' (Submodule.span ℝ K₁ : Set F))
    have hsp : F.subtype '' (Submodule.span ℝ K₁ : Set F) = (Submodule.span ℝ K : Set E) := by
      rw [← Submodule.map_coe F.subtype (Submodule.span ℝ K₁), Submodule.map_span, hK₁_img]
    rw [hsp]
    exact y.property
  exact exists_continuousLinearMap_injective_zeroAtInfty_of_wcg hK₁ hspan₁

/-- **Amir–Lindenstrauss theorem (Eberlein compact embedding)**: every compact subset $K$ of
`WeakSpace ℝ E` (in a real Banach space $E : \mathrm{Type}\,u$) embeds homeomorphically into
$\{f : T \to \mathbb{R} \mid f \to 0 \text{ along cofinite}\}$ equipped with the subspace
topology from the pointwise product $T \to \mathbb{R}$ for some $T : \mathrm{Type}\,u$. -/
theorem exists_isEmbedding_zeroAtInfty_pointwise_of_isCompact
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set (WeakSpace ℝ E)} (hK : IsCompact K) :
    ∃ (T : Type u) (f : K → {g : T → ℝ | Tendsto g cofinite (𝓝 0)}),
      Topology.IsEmbedding f := by
  let K₀ : Set E := (toWeakSpace ℝ E) ⁻¹' K
  have hK₀ : IsCompact (toWeakSpace ℝ E '' K₀) := by
    rwa [Set.image_preimage_eq _ (toWeakSpace ℝ E).surjective]
  let F : Submodule ℝ E := (Submodule.span ℝ K₀).topologicalClosure
  obtain ⟨Γ, tΓ, hdisc, T, -, hTinj⟩ :=
    exists_continuousLinearMap_injective_zeroAtInfty_of_isCompact hK₀
  let : TopologicalSpace Γ := tΓ
  let : DiscreteTopology Γ := hdisc
  let memF : ∀ w : K, (toWeakSpace ℝ E).symm w.val ∈ F := fun w ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span w.property)
  let f : K → {g : Γ → ℝ | Tendsto g cofinite (𝓝 0)} := fun w ↦
    ⟨T ⟨(toWeakSpace ℝ E).symm w.val, memF w⟩,
      ZeroAtInftyContinuousMap.tendsto_cofinite (T ⟨(toWeakSpace ℝ E).symm w.val, memF w⟩)⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun γ ↦ ?_) _
    let φ : StrongDual ℝ F := (ZeroAtInftyContinuousMap.evalCLM ℝ γ).comp T
    obtain ⟨ψ, hψ, -⟩ := exists_extension_norm_eq F φ
    have heq : (fun w : K ↦ (T ⟨(toWeakSpace ℝ E).symm w.val, memF w⟩) γ) =
        fun w : K ↦ ψ ((toWeakSpace ℝ E).symm w.val) := by
      ext w
      simpa [φ] using (hψ ⟨(toWeakSpace ℝ E).symm w.val, memF w⟩).symm
    rw [heq]
    exact (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) ψ).comp continuous_subtypeVal
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦ by
    have hT : T ⟨(toWeakSpace ℝ E).symm w₁.val, memF w₁⟩ =
        T ⟨(toWeakSpace ℝ E).symm w₂.val, memF w₂⟩ := by
      ext γ; exact congrFun (congrArg Subtype.val h) γ
    have hx : (toWeakSpace ℝ E).symm w₁.val = (toWeakSpace ℝ E).symm w₂.val :=
      congrArg (Subtype.val : F → E) (hTinj hT)
    exact Subtype.ext ((toWeakSpace ℝ E).symm.injective hx)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ⟨Γ, f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding⟩

/-! ### Non-vacuity and infinite-dimensional witnesses on `C₀(I, ℝ)` -/

/-- Positive infinite-dimensional witness: for any discrete space $I$, the set
$\{0\} \cup \{e_i \mid i \in I\} \subseteq C_0(I, \mathbb{R})$ is weakly compact, contains $0$,
and spans a dense subspace of $C_0(I, \mathbb{R})$. -/
theorem isCompact_insert_zero_range_single_one (I : Type u) [TopologicalSpace I]
    [DiscreteTopology I] [DecidableEq I] :
    IsCompact (toWeakSpace ℝ C₀(I, ℝ) ''
      insert 0 (Set.range fun i : I ↦ ZeroAtInftyContinuousMap.single i (1 : ℝ))) ∧
    (0 : C₀(I, ℝ)) ∈
      insert 0 (Set.range fun i : I ↦ ZeroAtInftyContinuousMap.single i (1 : ℝ)) ∧
    closure (Submodule.span ℝ
      (insert 0 (Set.range fun i : I ↦ ZeroAtInftyContinuousMap.single i (1 : ℝ))) :
      Set C₀(I, ℝ)) = Set.univ := by
  classical
  let K : Set C₀(I, ℝ) :=
    insert 0 (Set.range fun i : I ↦ ZeroAtInftyContinuousMap.single i (1 : ℝ))
  have htend : Tendsto
      (fun i : I ↦ toWeakSpace ℝ C₀(I, ℝ) (ZeroAtInftyContinuousMap.single i (1 : ℝ)))
      cofinite (𝓝 0) := by
    have hinj : Function.Injective (WeakSpace.pairing ℝ C₀(I, ℝ)) := fun x y h ↦ by
      by_contra hne
      obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ)
        (show (toWeakSpace ℝ C₀(I, ℝ)).symm x ≠ (toWeakSpace ℝ C₀(I, ℝ)).symm y from
          fun h' ↦ hne ((toWeakSpace ℝ C₀(I, ℝ)).symm.injective h'))
      exact hf (DFunLike.congr_fun h f)
    refine (LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto
      (B := WeakSpace.pairing ℝ C₀(I, ℝ)) hinj).mpr fun φ ↦ ?_
    have hsum : Summable (fun i : I ↦ |φ (ZeroAtInftyContinuousMap.single i (1 : ℝ))|) := by
      refine summable_of_sum_le (c := ‖φ‖) (fun _ ↦ abs_nonneg _) (fun s ↦ ?_)
      let σ : I → ℝ := fun i ↦
        if 0 ≤ φ (ZeroAtInftyContinuousMap.single i (1 : ℝ)) then 1 else -1
      have hvec_norm : ‖∑ i ∈ s, ZeroAtInftyContinuousMap.single i (σ i)‖ ≤ 1 := by
        rw [← coe_nnNorm, ZeroAtInftyContinuousMap.nnnorm_sum_single]
        exact NNReal.coe_le_one.mpr (Finset.sup_le fun i _ ↦ by
          dsimp only [σ]; split_ifs <;> simp)
      have hsum_eq : (∑ i ∈ s, |φ (ZeroAtInftyContinuousMap.single i (1 : ℝ))|) =
          φ (∑ i ∈ s, ZeroAtInftyContinuousMap.single i (σ i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ZeroAtInftyContinuousMap.smul_single_one i (σ i), map_smul, smul_eq_mul]
        dsimp only [σ]
        split_ifs with hi
        · simp [abs_of_nonneg hi]
        · push Not at hi; rw [abs_of_neg hi, neg_one_mul]
      rw [hsum_eq]
      calc φ (∑ i ∈ s, ZeroAtInftyContinuousMap.single i (σ i))
          ≤ ‖φ (∑ i ∈ s, ZeroAtInftyContinuousMap.single i (σ i))‖ := Real.le_norm_self _
        _ ≤ ‖φ‖ * ‖∑ i ∈ s, ZeroAtInftyContinuousMap.single i (σ i)‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * 1 := by gcongr
        _ = ‖φ‖ := mul_one _
    have hev_eq : (fun i : I ↦ WeakSpace.pairing ℝ C₀(I, ℝ)
        (toWeakSpace ℝ C₀(I, ℝ) (ZeroAtInftyContinuousMap.single i (1 : ℝ))) φ) =
        fun i : I ↦ φ (ZeroAtInftyContinuousMap.single i (1 : ℝ)) := rfl
    have h0_eq : WeakSpace.pairing ℝ C₀(I, ℝ) (0 : WeakSpace ℝ C₀(I, ℝ)) φ = 0 :=
      map_zero φ
    rw [hev_eq, h0_eq]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using
      hsum.tendsto_cofinite_zero)
  have hK_comp : IsCompact (toWeakSpace ℝ C₀(I, ℝ) '' K) := by
    have himg : toWeakSpace ℝ C₀(I, ℝ) '' K =
        insert 0 (Set.range fun i : I ↦
          toWeakSpace ℝ C₀(I, ℝ) (ZeroAtInftyContinuousMap.single i (1 : ℝ))) := by
      ext w
      simp only [K, Set.image_insert_eq, map_zero, Set.mem_insert_iff, Set.mem_image,
        Set.mem_range, exists_exists_eq_and]
    rw [himg]
    exact htend.isCompact_insert_range_of_cofinite
  refine ⟨hK_comp, Set.mem_insert _ _, ?_⟩
  rw [Submodule.span_insert_zero]
  exact ZeroAtInftyContinuousMap.dense_span_single_one.closure_eq

/-- Positive infinite-dimensional separable witness: `C₀(ULift.{u} ℕ, ℝ)` admits an injective
contractive continuous linear map into `C₀(Γ, ℝ)` for a discrete space `Γ : Type u`. -/
theorem zeroAtInfty_nat_wcg_witness :
    ∃ (Γ : Type u) (_ : TopologicalSpace Γ), DiscreteTopology Γ ∧
      ∃ T : C₀(ULift.{u} ℕ, ℝ) →L[ℝ] C₀(Γ, ℝ), ‖T‖ ≤ 1 ∧ Function.Injective T := by
  classical
  exact exists_continuousLinearMap_injective_zeroAtInfty_of_wcg
    (isCompact_insert_zero_range_single_one (ULift.{u} ℕ)).1
    (isCompact_insert_zero_range_single_one (ULift.{u} ℕ)).2.2

/-- Positive non-separable infinite-dimensional witness in arbitrary universe $u$: for
$I = (\mathrm{succ}\,\aleph_0).\mathrm{ord}.\mathrm{ToType}$ with the discrete topology,
$C_0(I, \mathbb{R})$ satisfies all hypotheses of `WeakSpace.exists_pri_of_wcg` for
$\kappa = \mathrm{succ}\,\aleph_0$ and admits an injective contractive continuous linear map into
$C_0(\Gamma, \mathbb{R})$. -/
theorem zeroAtInfty_uncountable_pri_witness :
    ∃ (I : Type u) (_ : TopologicalSpace I) (_ : DiscreteTopology I)
      (K S : Set C₀(I, ℝ)) (κ : Cardinal.{u}),
      Cardinal.aleph0 < κ ∧
      IsCompact (toWeakSpace ℝ C₀(I, ℝ) '' K) ∧
      (0 : C₀(I, ℝ)) ∈ K ∧
      closure (Submodule.span ℝ K : Set C₀(I, ℝ)) = Set.univ ∧
      Dense S ∧ #S ≤ κ ∧
      ∃ (Γ : Type u) (_ : TopologicalSpace Γ), DiscreteTopology Γ ∧
        ∃ T : C₀(I, ℝ) →L[ℝ] C₀(Γ, ℝ), ‖T‖ ≤ 1 ∧ Function.Injective T := by
  classical
  let κ : Cardinal.{u} := Order.succ Cardinal.aleph0
  let I : Type u := κ.ord.ToType
  let : TopologicalSpace I := ⊥
  let hdiscI : DiscreteTopology I := discreteTopology_bot I
  let K : Set C₀(I, ℝ) :=
    insert 0 (Set.range fun i : I ↦ ZeroAtInftyContinuousMap.single i (1 : ℝ))
  have hK := isCompact_insert_zero_range_single_one I
  let : Module ℚ C₀(I, ℝ) := Module.compHom C₀(I, ℝ) (algebraMap ℚ ℝ)
  let B : Set C₀(I, ℝ) := Set.range fun i : I ↦ ZeroAtInftyContinuousMap.single i (1 : ℝ)
  let S : Set C₀(I, ℝ) := (Submodule.span ℚ B : Set C₀(I, ℝ))
  refine ⟨I, inferInstance, hdiscI, K, S, κ, Order.lt_succ Cardinal.aleph0,
    hK.1, hK.2.1, hK.2.2, ?_, ?_,
    exists_continuousLinearMap_injective_zeroAtInfty_of_wcg hK.1 hK.2.2⟩
  · have hcl : closure S = Set.univ := by
      rw [closure_rat_submodule_eq_topologicalClosure (Submodule.span ℚ B)]
      have hsub : Submodule.span ℝ B ≤ Submodule.span ℝ S :=
        Submodule.span_mono Submodule.subset_span
      have hdense : Dense (Submodule.span ℝ B : Set C₀(I, ℝ)) :=
        ZeroAtInftyContinuousMap.dense_span_single_one
      exact eq_univ_iff_forall.mpr fun f ↦
        closure_minimal (SetLike.coe_mono hsub |>.trans (Submodule.le_topologicalClosure _))
          (Submodule.isClosed_topologicalClosure _) (hdense.closure_eq.symm ▸ Set.mem_univ f)
    exact dense_iff_closure_eq.mpr hcl
  · have hB_card : #B ≤ κ := by
      refine Cardinal.mk_range_le.trans ?_
      rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact cardinalMk_span_rat_le (Order.le_succ Cardinal.aleph0) hB_card

end WeakSpace
