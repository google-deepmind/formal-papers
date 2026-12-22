module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.BandProjection

import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weak*-Sequential Compactness of Dual Balls, Discrete Order Intervals, and Disjoint Sequences

This module develops the dual-ball and principal-band machinery underlying Gelfand–Phillips spaces,
Buhvalov's theorem, norm-compactness of order intervals in discrete order-continuous Banach
lattices, and normalized disjoint sequences in infinite-dimensional order-continuous Banach
lattices:

1. **Weak*-sequentially compact dual balls and Gelfand–Phillips spaces** (`thm:blo-db-gpp-wcg`):
   - `BanachLattice.hasGelfandPhillipsProperty_of_isSeqCompact_weakStarClosedBall`: every real
     Banach space whose dual unit ball is weak*-sequentially compact has the Gelfand–Phillips
     property.
   - `BanachLattice.isSeqCompact_weakStarClosedBall_of_separableSpace` and
     `BanachLattice.hasGelfandPhillipsProperty_of_separableSpace`: separable real Banach spaces.
   - `BanachLattice.isSeqCompact_weakStarClosedBall_of_weakCompact_dense_span` and
     `BanachLattice.hasGelfandPhillipsProperty_of_weakCompact_dense_span`: the Amir–Lindenstrauss
     criterion for spaces with a weakly compact convex subset of norm-dense linear span.
   - `BanachLattice.isSeqCompact_weakStarClosedBall_of_surjective_inclusionInDoubleDual` and
     `BanachLattice.hasGelfandPhillipsProperty_of_surjective_inclusionInDoubleDual`: reflexive real
     normed spaces.
2. **Principal band projections and Gelfand–Phillips property of principal bands**
   (`prop:blo-db-principal-band`):
   - `BanachLattice.principalBandProj_idem`, `BanachLattice.mem_range_principalBandProj_iff`,
     `BanachLattice.isClosed_range_principalBandProj`,
     `BanachLattice.principalBandProj_eq_self_of_mem_Icc`.
   - `BanachLattice.isSeqCompact_weakStarClosedBall_range_principalBandProj` and
     `BanachLattice.hasGelfandPhillipsProperty_range_principalBandProj`: every principal band
     `(principalBandProj hu).range` in an order-continuous Banach lattice has weak*-sequentially
     compact dual unit ball and the Gelfand–Phillips property.
3. **Discrete order-continuous Banach lattices** (`thm:blo-db-discrete-compact-icc`):
   - `BanachLattice.IsDiscreteElement.smul` and
     `BanachLattice.range_principalBandProj_of_isDiscreteElement`.
   - `BanachLattice.isCompact_Icc_of_isDiscreteBanachLattice_of_hasOrderContinuousNorm`: every
     discrete real Banach lattice with order-continuous norm has norm-compact order intervals
     `Set.Icc a b`.
4. **Infinite-dimensional normalized disjoint sequences** (`thm:blo-db-inf-dim-disjoint`):
   - `BanachLattice.exists_isDisjointSeq_norm_eq_one_of_not_finiteDimensional`: every
     infinite-dimensional normed Riesz space over `ℝ` with order-continuous norm contains a
     nonnegative pairwise disjoint sequence of norm-one elements.

## Main declarations

- `BanachLattice.hasGelfandPhillipsProperty_of_isSeqCompact_weakStarClosedBall`
- `BanachLattice.isSeqCompact_weakStarClosedBall_of_separableSpace`
- `BanachLattice.hasGelfandPhillipsProperty_of_separableSpace`
- `BanachLattice.isSeqCompact_weakStarClosedBall_of_weakCompact_dense_span`
- `BanachLattice.hasGelfandPhillipsProperty_of_weakCompact_dense_span`
- `BanachLattice.isSeqCompact_weakStarClosedBall_of_surjective_inclusionInDoubleDual`
- `BanachLattice.hasGelfandPhillipsProperty_of_surjective_inclusionInDoubleDual`
- `BanachLattice.principalBandProj_idem`, `BanachLattice.mem_range_principalBandProj_iff`,
  `BanachLattice.isClosed_range_principalBandProj`,
  `BanachLattice.principalBandProj_eq_self_of_mem_Icc`
- `BanachLattice.isSeqCompact_weakStarClosedBall_range_principalBandProj`
- `BanachLattice.hasGelfandPhillipsProperty_range_principalBandProj`
- `BanachLattice.IsDiscreteElement.smul`,
  `BanachLattice.range_principalBandProj_of_isDiscreteElement`
- `BanachLattice.isCompact_Icc_of_isDiscreteBanachLattice_of_hasOrderContinuousNorm`
- `BanachLattice.exists_isDisjointSeq_norm_eq_one_of_not_finiteDimensional`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set TopologicalSpace Topology
open scoped Pointwise

namespace BanachLattice

/-! ### 1. Weak*-Sequential Compactness of Dual Balls and Gelfand–Phillips Spaces -/

section WeakStarDualBall

private lemma image_toWeakDual_closedBall_eq {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ X) 1 =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1 :=
  StrongDual.toWeakDual.toEquiv.image_eq_preimage_symm _

private lemma exists_finset_uniform_cover_closedBall {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X]
    (hball : IsSeqCompact (StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {A : Set X} (hA : IsLimitedSet A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (StrongDual ℝ X),
      (∀ g ∈ t, g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1) ∧
        ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
          ∃ g ∈ t, ∀ x ∈ A, |(f - g) x| ≤ δ := by
  classical
  by_contra hnot
  push Not at hnot
  have hstep (s : Finset (StrongDual ℝ X)) :
      ∃ f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
        (∀ g ∈ s, g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1) →
          ∀ g ∈ s, ∃ x ∈ A, δ < |(f - g) x| := by
    by_cases hs : ∀ g ∈ s, g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1
    · obtain ⟨f, hfB, hfg⟩ := hnot s hs
      exact ⟨f, hfB, fun _ ↦ hfg⟩
    · exact ⟨0, mem_closedBall_self zero_le_one, fun h ↦ (hs h).elim⟩
  choose nxt hnxtB hnxt_sep using hstep
  let S : ℕ → Finset (StrongDual ℝ X) := Nat.rec ∅ fun _ s ↦ insert (nxt s) s
  have hS_sub : ∀ n g, g ∈ S n → g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := fun n ↦ by
    induction n with
    | zero => intro g hg; exact (Finset.notMem_empty g hg).elim
    | succ n ih =>
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgS
      · exact hnxtB (S n)
      · exact ih g hgS
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun _ ↦ Finset.subset_insert _ _
  let f : ℕ → StrongDual ℝ X := fun n ↦ nxt (S n)
  have hf_sep {m n : ℕ} (hmn : m < n) : ∃ x ∈ A, δ < |(f n - f m) x| := by
    have hmem : f m ∈ S n :=
      hS_mono (Nat.succ_le_of_lt hmn) (Finset.mem_insert_self _ _)
    exact hnxt_sep (S n) (hS_sub n) (f m) hmem
  obtain ⟨_, ⟨f₀, _, rfl⟩, φ, hφ, hlim⟩ :=
    hball (fun n ↦ mem_image_of_mem StrongDual.toWeakDual (hnxtB (S n)))
  have hws : ∀ x : X, Tendsto (fun k ↦ (f (φ k) - f₀) x) atTop (𝓝 0) := fun x ↦ by
    have hx : Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (f₀ x)) :=
      (WeakDual.tendsto_iff_forall_eval_tendsto.mp hlim) x
    have hsub : Tendsto (fun k ↦ f (φ k) x - f₀ x) atTop (𝓝 (f₀ x - f₀ x)) :=
      hx.sub_const (f₀ x)
    rwa [sub_self] at hsub
  obtain ⟨K, hK⟩ := eventually_atTop.mp (isLimitedSet_iff.mp hA |>.2 _ hws (δ / 3) (by positivity))
  obtain ⟨x, hxA, hgt⟩ := hf_sep (hφ (Nat.lt_succ_self K))
  have h1 := hK K le_rfl x hxA
  have h2 := hK (K + 1) (Nat.le_succ K) x hxA
  have htri : |(f (φ (K + 1)) - f (φ K)) x| ≤
      |(f (φ (K + 1)) - f₀) x| + |(f (φ K) - f₀) x| := by
    have heq : (f (φ (K + 1)) - f (φ K)) x =
        (f (φ (K + 1)) - f₀) x - (f (φ K) - f₀) x := by simp
    rw [heq]
    exact abs_sub _ _
  linarith

/-- If the closed unit ball of `StrongDual ℝ X` is weak*-sequentially compact, then the real Banach
space `X` has the Gelfand–Phillips property. -/
theorem hasGelfandPhillipsProperty_of_isSeqCompact_weakStarClosedBall {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hball : IsSeqCompact (StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ X) 1)) :
    HasGelfandPhillipsProperty X where
  isCompact_closure_of_isLimitedSet A hA := by
    suffices htot : TotallyBounded A from htot.closure.isCompact_of_isClosed isClosed_closure
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact totallyBounded_empty
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, htB, hcover⟩ :=
      exists_finset_uniform_cover_closedBall hball hA (by positivity : 0 < ε / 4)
    let evalMap : X → (t → ℝ) := fun x g ↦ (g : StrongDual ℝ X) x
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA.isBounded
    have heval_sub : evalMap '' A ⊆ Metric.closedBall (0 : t → ℝ) (max C 0) := by
      rintro _ ⟨x, hxA, rfl⟩
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).mpr fun g ↦ ?_
      have hg1 : ‖(g : StrongDual ℝ X)‖ ≤ 1 := mem_closedBall_zero_iff.mp (htB g.val g.property)
      exact ((g : StrongDual ℝ X).le_opNorm x).trans
        ((mul_le_of_le_one_left (norm_nonneg x) hg1).trans ((hC x hxA).trans (le_max_left C 0)))
    have heval_tot : TotallyBounded (evalMap '' A) :=
      (ProperSpace.isCompact_closedBall (0 : t → ℝ) (max C 0)).totallyBounded.subset heval_sub
    obtain ⟨u, hufin, hu⟩ :=
      Metric.totallyBounded_iff.mp heval_tot (ε / 8) (by positivity)
    classical
    let u' : Set (t → ℝ) := {y ∈ u | (evalMap '' A ∩ Metric.ball y (ε / 8)).Nonempty}
    have hu'_fin : u'.Finite := hufin.subset fun _ hy ↦ hy.1
    have : Finite u' := hu'_fin.to_subtype
    have hpick : ∀ y : u', ∃ a ∈ A, evalMap a ∈ Metric.ball y.val (ε / 8) := fun y ↦ by
      obtain ⟨_, ⟨a, haA, rfl⟩, hay⟩ := y.property.2
      exact ⟨a, haA, hay⟩
    choose center hcenterA hcenter_ball using hpick
    refine ⟨range center, finite_range center, fun x hxA ↦ ?_⟩
    obtain ⟨y, hyu, hxy⟩ := mem_iUnion₂.mp (hu (mem_image_of_mem evalMap hxA))
    have hy' : y ∈ u' := ⟨hyu, evalMap x, mem_image_of_mem evalMap hxA, hxy⟩
    let a := center ⟨y, hy'⟩
    refine mem_iUnion₂.mpr ⟨a, ⟨⟨y, hy'⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    rcases eq_or_ne (x - a) 0 with h0 | hne
    · rw [h0, norm_zero]; exact hε
    · obtain ⟨f, hf_norm, hf_eval⟩ := exists_dual_vector ℝ (x - a) (norm_ne_zero_iff.mpr hne)
      have hfB : f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 :=
        mem_closedBall_zero_iff.mpr hf_norm.le
      obtain ⟨g, hgt, hfg⟩ := hcover f hfB
      have hg_diff : |g (x - a)| < ε / 4 := by
        have hd : dist (evalMap x) (evalMap a) < ε / 4 := calc
          dist (evalMap x) (evalMap a)
              ≤ dist (evalMap x) y + dist y (evalMap a) := dist_triangle _ _ _
          _ = dist (evalMap x) y + dist (evalMap a) y := by rw [dist_comm y]
          _ < ε / 8 + ε / 8 := add_lt_add hxy (hcenter_ball ⟨y, hy'⟩)
          _ = ε / 4 := by ring
        have hcoord : ‖(evalMap x - evalMap a) ⟨g, hgt⟩‖ ≤ ‖evalMap x - evalMap a‖ :=
          norm_le_pi_norm (evalMap x - evalMap a) ⟨g, hgt⟩
        rw [dist_eq_norm] at hd
        have heq : (evalMap x - evalMap a) ⟨g, hgt⟩ = g (x - a) := by
          simp [evalMap, map_sub]
        rw [heq, Real.norm_eq_abs] at hcoord
        exact hcoord.trans_lt hd
      have hfx : |(f - g) x| ≤ ε / 4 := hfg x hxA
      have hfa : |(f - g) a| ≤ ε / 4 := hfg a (hcenterA ⟨y, hy'⟩)
      have hval : ‖x - a‖ = (f - g) x - (f - g) a + g (x - a) := by
        have hf1 : f (x - a) = ‖x - a‖ := by simpa using hf_eval
        rw [← hf1, map_sub]; simp; ring
      have hbound : ‖x - a‖ ≤ |(f - g) x| + |(f - g) a| + |g (x - a)| := by
        have h1 : ‖x - a‖ ≤ |(f - g) x - (f - g) a + g (x - a)| := hval ▸ le_abs_self ‖x - a‖
        have h2 := abs_add_le ((f - g) x - (f - g) a) (g (x - a))
        have h3 := abs_sub ((f - g) x) ((f - g) a)
        linarith
      linarith

/-- Every separable real seminormed space has weak*-sequentially compact dual closed unit ball. -/
theorem isSeqCompact_weakStarClosedBall_of_separableSpace {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] :
    IsSeqCompact (StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ X) 1) := by
  rw [image_toWeakDual_closedBall_eq]
  exact WeakDual.isSeqCompact_closedBall ℝ X 0 1

/-- Every separable real Banach space has the Gelfand–Phillips property. -/
theorem hasGelfandPhillipsProperty_of_separableSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X] [CompleteSpace X] :
    HasGelfandPhillipsProperty X :=
  hasGelfandPhillipsProperty_of_isSeqCompact_weakStarClosedBall
    isSeqCompact_weakStarClosedBall_of_separableSpace

/-! #### Amir–Lindenstrauss Dual-Ball Lemma -/

/-- Positive normalized functionals on `C(Kw, ℝ)` pull back along weak-compact evaluation to
weak*-continuous evaluations at points of `K`. -/
private lemma exists_mem_of_positive_state_on_weakCompact {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact (toWeakSpace ℝ X '' K))
    (R : StrongDual ℝ X →L[ℝ] C(↥(toWeakSpace ℝ X '' K), ℝ))
    (hR : ∀ (f : StrongDual ℝ X) (x : X) (hx : x ∈ K),
      R f ⟨toWeakSpace ℝ X x, x, hx, rfl⟩ = f x)
    {Ψ : StrongDual ℝ C(↥(toWeakSpace ℝ X '' K), ℝ)}
    (hΨ_pos : ∀ ⦃g : C(↥(toWeakSpace ℝ X '' K), ℝ)⦄, 0 ≤ g → 0 ≤ Ψ g)
    (hΨ_one : Ψ (ContinuousMap.const ↥(toWeakSpace ℝ X '' K) 1) = 1) :
    ∃ x₀ ∈ K, ∀ f : StrongDual ℝ X, Ψ (R f) = f x₀ := by
  let Kw : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' K
  let JW := NormedSpace.inclusionInDoubleDualWeak ℝ X
  let W : Set (WeakDual ℝ (StrongDual ℝ X)) := JW '' Kw
  have hW_cpt : IsCompact W := hK_cpt.image JW.continuous
  have hW_conv : Convex ℝ W := by
    have heq : W = (JW.toLinearMap.comp (toWeakSpace ℝ X).toLinearMap) '' K := by
      ext φ; simp [W, Kw]
    rw [heq]
    exact hK_conv.linear_image _
  let ψw : WeakDual ℝ (StrongDual ℝ X) := StrongDual.toWeakDual (Ψ.comp R)
  have hmem : ψw ∈ W := by
    by_contra hnot
    obtain ⟨l, u, hlW, huψ⟩ := geometric_hahn_banach_closed_point hW_conv hW_cpt.isClosed hnot
    obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply l
    have hle_u : ContinuousMap.const Kw u - R f ≥ 0 := by
      intro ⟨_, x, hxK, rfl⟩
      change 0 ≤ u - R f ⟨toWeakSpace ℝ X x, x, hxK, rfl⟩
      rw [hR f x hxK]
      have haW : JW (toWeakSpace ℝ X x) ∈ W := ⟨toWeakSpace ℝ X x, ⟨x, hxK, rfl⟩, rfl⟩
      have hlt : l (JW (toWeakSpace ℝ X x)) < u := hlW _ haW
      rw [hf] at hlt
      have heval : JW (toWeakSpace ℝ X x) f = f x := rfl
      linarith
    have hΨ_bound : 0 ≤ Ψ (ContinuousMap.const Kw u - R f) := hΨ_pos hle_u
    have hconst : ContinuousMap.const Kw u = u • ContinuousMap.const Kw (1 : ℝ) := by
      ext; simp
    rw [map_sub, hconst, map_smul, smul_eq_mul, hΨ_one, mul_one] at hΨ_bound
    have hgt : u < Ψ (R f) := by
      rw [hf] at huψ; exact huψ
    linarith
  obtain ⟨_, ⟨x₀, hx₀K, rfl⟩, hψ_eq⟩ := hmem
  refine ⟨x₀, hx₀K, fun f ↦ ?_⟩
  exact congrArg (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦ φ f) hψ_eq.symm

/-- **Amir–Lindenstrauss dual-ball lemma**: if a real normed space `X` contains a convex weakly
compact subset `K` whose linear span is norm-dense in `X`, then the closed unit ball of
`StrongDual ℝ X` is weak*-sequentially compact. -/
theorem isSeqCompact_weakStarClosedBall_of_weakCompact_dense_span {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact (toWeakSpace ℝ X '' K))
    (hK_dense : Dense (Submodule.span ℝ K : Set X)) :
    IsSeqCompact (StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ X) 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have : Subsingleton (StrongDual ℝ X) := ⟨fun f g ↦ by
      ext x
      have hx0 : x = 0 := by
        have hmem : x ∈ closure (Submodule.span ℝ (∅ : Set X) : Set X) := hK_dense x
        rw [Submodule.span_empty, Submodule.bot_coe, isClosed_singleton.closure_eq] at hmem
        exact mem_singleton_iff.mp hmem
      rw [hx0, map_zero, map_zero]⟩
    have : Subsingleton (WeakDual ℝ X) := StrongDual.toWeakDual.symm.injective.subsingleton
    intro φ hφ
    exact ⟨φ 0, hφ 0, id, strictMono_id, tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _⟩
  let Kw : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' K
  have : CompactSpace Kw := isCompact_iff_compactSpace.mp hK_cpt
  have hK_bdd : Bornology.IsBounded K := by
    have hpre := hK_cpt.isBounded_toWeakSpace_preimage
    rwa [preimage_image_eq _ (toWeakSpace ℝ X).injective] at hpre
  obtain ⟨M, hMK⟩ := isBounded_iff_forall_norm_le.mp hK_bdd
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  let Rlin : StrongDual ℝ X →ₗ[ℝ] C(Kw, ℝ) :=
    { toFun := fun f ↦
        ⟨fun w : Kw ↦ f ((toWeakSpace ℝ X).symm w.val),
          (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) f).comp continuous_subtypeVal⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl }
  let R : StrongDual ℝ X →L[ℝ] C(Kw, ℝ) := Rlin.mkContinuous M' fun f ↦ by
    refine (ContinuousMap.norm_le _ (mul_nonneg hM'0 (norm_nonneg f))).mpr fun ⟨_, x, hxK, rfl⟩ ↦ ?_
    change ‖f ((toWeakSpace ℝ X).symm (toWeakSpace ℝ X x))‖ ≤ M' * ‖f‖
    rw [LinearEquiv.symm_apply_apply, mul_comm]
    exact (f.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left ((hMK x hxK).trans (le_max_left M 0)) (norm_nonneg f))
  have hR_apply (f : StrongDual ℝ X) (x : X) (hx : x ∈ K) :
      R f ⟨toWeakSpace ℝ X x, x, hx, rfl⟩ = f x := by
    change f ((toWeakSpace ℝ X).symm (toWeakSpace ℝ X x)) = f x
    rw [LinearEquiv.symm_apply_apply]
  have : IsOrderedAddMonoid C(Kw, ℝ) :=
    { add_le_add_left := fun _ _ hfg c w ↦ add_le_add_left (hfg w) (c w) }
  have : PosSMulMono ℝ C(Kw, ℝ) :=
    ⟨fun _ hc _ _ hfg w ↦ mul_le_mul_of_nonneg_left (hfg w) hc⟩
  have : HasSolidNorm C(Kw, ℝ) :=
    ⟨fun f g hfg ↦ (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun w ↦
      (HasSolidNorm.solid (hfg w)).trans (g.norm_coe_le_norm w)⟩
  have hpos_cont : ∀ Ψ : StrongDual ℝ C(Kw, ℝ), (∀ ⦃g : C(Kw, ℝ)⦄, 0 ≤ g → 0 ≤ Ψ g) →
      Continuous (fun φ : WeakDual ℝ X ↦ Ψ (R (WeakDual.toStrongDual φ))) := fun Ψ hΨ ↦ by
    let oneK : C(Kw, ℝ) := ContinuousMap.const Kw 1
    have hone0 : 0 ≤ oneK := fun _ ↦ zero_le_one
    rcases (hΨ hone0).eq_or_lt with h0 | hpos
    · have hΨ_zero : ∀ g : C(Kw, ℝ), Ψ g = 0 := fun g ↦ by
        have h1 : 0 ≤ ‖g‖ • oneK - g := ContinuousMap.le_def.mpr fun w ↦ by
          change 0 ≤ ‖g‖ * 1 - g w
          linarith [g.apply_le_norm w]
        have h2 : 0 ≤ ‖g‖ • oneK + g := ContinuousMap.le_def.mpr fun w ↦ by
          change 0 ≤ ‖g‖ * 1 + g w
          linarith [g.neg_norm_le_apply w]
        have hp1 := hΨ h1
        have hp2 := hΨ h2
        rw [map_sub, map_smul, smul_eq_mul, ← h0, mul_zero, zero_sub] at hp1
        rw [map_add, map_smul, smul_eq_mul, ← h0, mul_zero, zero_add] at hp2
        linarith
      simpa [hΨ_zero] using continuous_const
    · let c : ℝ := Ψ oneK
      let Ψ₁ : StrongDual ℝ C(Kw, ℝ) := c⁻¹ • Ψ
      have hΨ₁_pos : ∀ ⦃g : C(Kw, ℝ)⦄, 0 ≤ g → 0 ≤ Ψ₁ g := fun g hg ↦
        mul_nonneg (inv_nonneg.mpr hpos.le) (hΨ hg)
      have hΨ₁_one : Ψ₁ oneK = 1 := inv_mul_cancel₀ hpos.ne'
      obtain ⟨x₀, _, hx₀_eval⟩ :=
        exists_mem_of_positive_state_on_weakCompact hK_conv hK_cpt R hR_apply hΨ₁_pos hΨ₁_one
      have heq : (fun φ : WeakDual ℝ X ↦ Ψ (R (WeakDual.toStrongDual φ))) =
          fun φ ↦ c * φ x₀ := by
        ext φ
        have h1 : c⁻¹ * Ψ (R (WeakDual.toStrongDual φ)) = φ x₀ :=
          hx₀_eval (WeakDual.toStrongDual φ)
        have h2 :
            Ψ (R (WeakDual.toStrongDual φ)) = c * (c⁻¹ * Ψ (R (WeakDual.toStrongDual φ))) := by
          rw [mul_inv_cancel_left₀ hpos.ne']
        rw [h2, h1]
      rw [heq]
      exact continuous_const.mul (WeakDual.continuous_eval continuous_id x₀)
  have hmap_cont :
      Continuous (fun φ : WeakDual ℝ X ↦ toWeakSpace ℝ C(Kw, ℝ) (R (WeakDual.toStrongDual φ))) := by
    refine WeakSpace.continuous_of_continuous_eval fun Φ ↦ ?_
    let fp : StrongDual ℝ C(Kw, ℝ) := dualPosPart Φ
    let fn : StrongDual ℝ C(Kw, ℝ) := fp - Φ
    have hfp_cont := hpos_cont fp (fun _ hg ↦ dualPosPart_nonneg Φ hg)
    have hfn_cont := hpos_cont fn (fun g hg ↦ by
      change 0 ≤ fp g - Φ g; linarith [apply_le_dualPosPart Φ hg])
    have heq : (fun φ : WeakDual ℝ X ↦ Φ (R (WeakDual.toStrongDual φ))) =
        fun φ ↦ fp (R (WeakDual.toStrongDual φ)) - fn (R (WeakDual.toStrongDual φ)) := by
      ext φ; change Φ _ = fp _ - (fp _ - Φ _); ring
    exact heq ▸ hfp_cont.sub hfn_cont
  have hRB_cpt :
      IsCompact (toWeakSpace ℝ C(Kw, ℝ) '' (R '' Metric.closedBall 0 1)) := by
    have himg : toWeakSpace ℝ C(Kw, ℝ) '' (R '' Metric.closedBall 0 1) =
        (fun φ : WeakDual ℝ X ↦ toWeakSpace ℝ C(Kw, ℝ) (R (WeakDual.toStrongDual φ))) ''
          (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) := by
      ext w; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨_, ⟨f, hfB, rfl⟩, rfl⟩
        exact ⟨StrongDual.toWeakDual f, hfB, rfl⟩
      · rintro ⟨φ, hφB, rfl⟩
        exact ⟨R (WeakDual.toStrongDual φ), ⟨WeakDual.toStrongDual φ, hφB, rfl⟩, rfl⟩
    rw [himg]
    exact (WeakDual.isCompact_closedBall 0 1).image hmap_cont
  have hRB_seq : IsSeqCompact (toWeakSpace ℝ C(Kw, ℝ) '' (R '' Metric.closedBall 0 1)) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hRB_cpt
  intro φ_seq hφ_seq
  let f : ℕ → StrongDual ℝ X := fun n ↦ WeakDual.toStrongDual (φ_seq n)
  have hfB : ∀ n, f n ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := fun n ↦ by
    obtain ⟨g, hgB, hg_eq⟩ := hφ_seq n
    simpa [f, ← hg_eq] using hgB
  obtain ⟨_, ⟨g₀, _, rfl⟩, σ, hσ, hlim_w⟩ :=
    hRB_seq (fun n ↦ ⟨R (f n), ⟨f n, hfB n, rfl⟩, rfl⟩)
  have hK_conv_pt : ∀ x ∈ K, ∃ c : ℝ, Tendsto (fun k ↦ f (σ k) x) atTop (𝓝 c) := fun x hxK ↦ by
    let w : Kw := ⟨toWeakSpace ℝ X x, x, hxK, rfl⟩
    let ev : StrongDual ℝ C(Kw, ℝ) := ContinuousMap.evalCLM ℝ w
    have hev : Tendsto (fun k ↦ ev (R (f (σ k)))) atTop (𝓝 (ev g₀)) :=
      ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ C(Kw, ℝ)) ev).tendsto
        (toWeakSpace ℝ C(Kw, ℝ) g₀)).comp hlim_w
    refine ⟨g₀ w, hev.congr fun k ↦ ?_⟩
    exact hR_apply (f (σ k)) x hxK
  let convSub : Submodule ℝ X :=
    { carrier := {z : X | ∃ c : ℝ, Tendsto (fun k ↦ f (σ k) z) atTop (𝓝 c)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by simpa [map_add] using h₁.add h₂⟩
      smul_mem' := fun r _ ⟨c, h⟩ ↦ ⟨r * c, by simpa [map_smul] using h.const_mul r⟩ }
  have hspan_conv : Submodule.span ℝ K ≤ convSub := Submodule.span_le.mpr hK_conv_pt
  have hall_conv : ∀ z : X, ∃ c : ℝ, Tendsto (fun k ↦ f (σ k) z) atTop (𝓝 c) := fun z ↦ by
    refine CompleteSpace.complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨y, hzy, hy_span⟩ := Metric.dense_iff.mp hK_dense z (ε / 3) (by positivity)
    obtain ⟨c, hy_lim⟩ := hspan_conv hy_span
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy_lim.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    rw [Real.dist_eq]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hzy
    have hfp1 : ‖f (σ p)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hfB (σ p))
    have hfq1 : ‖f (σ q)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hfB (σ q))
    have hp_zy : |f (σ p) (z - y)| ≤ ‖z - y‖ :=
      ((f (σ p)).le_opNorm (z - y)).trans (mul_le_of_le_one_left (norm_nonneg _) hfp1)
    have hq_zy : |f (σ q) (z - y)| ≤ ‖z - y‖ :=
      ((f (σ q)).le_opNorm (z - y)).trans (mul_le_of_le_one_left (norm_nonneg _) hfq1)
    have hpq_y : |f (σ p) y - f (σ q) y| < ε / 3 := by
      simpa [Real.dist_eq] using hN p hp q hq
    have hsplit : f (σ p) z - f (σ q) z =
        f (σ p) (z - y) + (f (σ p) y - f (σ q) y) - f (σ q) (z - y) := by
      simp [map_sub]
    have htri : |f (σ p) z - f (σ q) z| ≤
        |f (σ p) (z - y)| + |f (σ p) y - f (σ q) y| + |f (σ q) (z - y)| := by
      rw [hsplit]
      have h1 := abs_sub (f (σ p) (z - y) + (f (σ p) y - f (σ q) y)) (f (σ q) (z - y))
      have h2 := abs_add_le (f (σ p) (z - y)) (f (σ p) y - f (σ q) y)
      linarith
    linarith
  choose L hL using hall_conv
  let Llin : X →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun x y ↦ tendsto_nhds_unique (hL (x + y))
        (by simpa [map_add] using (hL x).add (hL y))
      map_smul' := fun r x ↦ tendsto_nhds_unique (hL (r • x))
        (by simpa [map_smul] using (hL x).const_mul r) }
  have hL_bound : ∀ z : X, ‖Llin z‖ ≤ 1 * ‖z‖ := fun z ↦ by
    rw [one_mul, Real.norm_eq_abs]
    exact le_of_tendsto ((continuous_abs.tendsto _).comp (hL z)) <| Eventually.of_forall fun k ↦
      ((f (σ k)).le_opNorm z).trans
        (mul_le_of_le_one_left (norm_nonneg z) (mem_closedBall_zero_iff.mp (hfB (σ k))))
  let f₀ : StrongDual ℝ X := Llin.mkContinuous 1 hL_bound
  have hf₀B : f₀ ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 :=
    mem_closedBall_zero_iff.mpr (LinearMap.mkContinuous_norm_le _ zero_le_one hL_bound)
  refine ⟨StrongDual.toWeakDual f₀, mem_image_of_mem _ hf₀B, σ, hσ, ?_⟩
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]
  intro z
  exact hL z

/-- **Amir–Lindenstrauss Gelfand–Phillips theorem**: every real Banach space admitting a convex
weakly compact subset of norm-dense linear span has the Gelfand–Phillips property. -/
theorem hasGelfandPhillipsProperty_of_weakCompact_dense_span {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {K : Set X}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact (toWeakSpace ℝ X '' K))
    (hK_dense : Dense (Submodule.span ℝ K : Set X)) :
    HasGelfandPhillipsProperty X :=
  hasGelfandPhillipsProperty_of_isSeqCompact_weakStarClosedBall
    (isSeqCompact_weakStarClosedBall_of_weakCompact_dense_span hK_conv hK_cpt hK_dense)

/-- Every reflexive real normed space has weak*-sequentially compact dual closed unit ball. -/
theorem isSeqCompact_weakStarClosedBall_of_surjective_inclusionInDoubleDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    IsSeqCompact (StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ X) 1) := by
  refine isSeqCompact_weakStarClosedBall_of_weakCompact_dense_span (convex_closedBall (0 : X) 1)
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 1) ?_
  have htop : Submodule.span ℝ (Metric.closedBall (0 : X) 1) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
    · rw [norm_eq_zero.mp hx0]; exact Submodule.zero_mem _
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hunit : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_cancel₀ hx0]
      have hmem := Submodule.smul_mem _ ‖x‖ (Submodule.subset_span hunit)
      rwa [smul_inv_smul₀ hx0] at hmem
  rw [htop]
  exact dense_univ

/-- Every reflexive real normed space has the Gelfand–Phillips property. -/
theorem hasGelfandPhillipsProperty_of_surjective_inclusionInDoubleDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    HasGelfandPhillipsProperty X := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  exact hasGelfandPhillipsProperty_of_isSeqCompact_weakStarClosedBall
    (isSeqCompact_weakStarClosedBall_of_surjective_inclusionInDoubleDual hrefl)

end WeakStarDualBall

/-! ### 2. Principal Band Range and Its Gelfand–Phillips Property -/

section PrincipalBandRange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

/-- Principal band projections are idempotent (`P_u (P_u x) = P_u x`). -/
@[simp, grind =]
theorem principalBandProj_idem {u : E} (hu : 0 ≤ u) (x : E) :
    principalBandProj hu (principalBandProj hu x) = principalBandProj hu x :=
  congrArg (fun T : E →L[ℝ] E ↦ T x) (principalBandProj_comp_of_le hu hu le_rfl)

/-- Membership in `(principalBandProj hu).range` is equivalent to `principalBandProj hu x = x`. -/
theorem mem_range_principalBandProj_iff {u x : E} (hu : 0 ≤ u) :
    x ∈ (principalBandProj hu).range ↔ principalBandProj hu x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ principalBandProj_idem hu y, fun hx ↦ ⟨x, hx⟩⟩

/-- The range `(principalBandProj hu).range` is norm-closed in `E`. -/
theorem isClosed_range_principalBandProj {u : E} (hu : 0 ≤ u) :
    IsClosed ((principalBandProj hu).range : Set E) := by
  have heq : ((principalBandProj hu).range : Set E) =
      {x : E | principalBandProj hu x = x} := by
    ext x; exact mem_range_principalBandProj_iff hu
  rw [heq]
  exact isClosed_eq (principalBandProj hu).continuous continuous_id

/-- Norm-closedness instance for `(principalBandProj hu).range` (supplying `CompleteSpace` when `E`
is complete). -/
instance instIsClosedRangePrincipalBandProj {u : E} (hu : 0 ≤ u) :
    IsClosed ((principalBandProj hu).range : Set E) :=
  isClosed_range_principalBandProj hu

private lemma principalBandProj_eq_self_of_nonneg_le_nsmul {u y : E} (hu : 0 ≤ u)
    (hy0 : 0 ≤ y) {m : ℕ} (hym : y ≤ m • u) : principalBandProj hu y = y := by
  refine tendsto_nhds_unique (tendsto_principalBandProj_of_nonneg hu hy0) ?_
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
  exact (inf_eq_left.mpr (hym.trans (nsmul_le_nsmul_left hu hn))).symm

/-- `principalBandProj hu` acts as the identity on the symmetric order interval `Set.Icc (-u) u`.
-/
theorem principalBandProj_eq_self_of_mem_Icc {u x : E} (hu : 0 ≤ u) (hx : x ∈ Set.Icc (-u) u) :
    principalBandProj hu x = x := by
  have hxp : x⁺ ≤ 1 • u := by rw [one_smul]; exact sup_le hx.2 hu
  have hxn : x⁻ ≤ 1 • u := by rw [one_smul]; exact sup_le (neg_le.mp hx.1) hu
  rw [← posPart_sub_negPart x, map_sub,
    principalBandProj_eq_self_of_nonneg_le_nsmul hu (posPart_nonneg x) hxp,
    principalBandProj_eq_self_of_nonneg_le_nsmul hu (negPart_nonneg x) hxn]

private lemma principalBandProj_posPart_negPart_of_eq_self {u x : E} (hu : 0 ≤ u)
    (hx : principalBandProj hu x = x) :
    principalBandProj hu x⁺ = x⁺ ∧ principalBandProj hu x⁻ = x⁻ := by
  let P := principalBandProj hu
  have hp_le : P x⁺ ≤ x⁺ := principalBandProj_le hu (posPart_nonneg x)
  have hn_le : P x⁻ ≤ x⁻ := principalBandProj_le hu (negPart_nonneg x)
  have hp0 : 0 ≤ P x⁺ := principalBandProj_nonneg hu (posPart_nonneg x)
  have hn0 : 0 ≤ P x⁻ := principalBandProj_nonneg hu (negPart_nonneg x)
  have hdiff : x⁺ - P x⁺ = x⁻ - P x⁻ := by
    have h1 : P x⁺ - P x⁻ = x⁺ - x⁻ := calc
      P x⁺ - P x⁻ = P (x⁺ - x⁻) := (map_sub P x⁺ x⁻).symm
      _ = P x := by rw [posPart_sub_negPart]
      _ = x := hx
      _ = x⁺ - x⁻ := (posPart_sub_negPart x).symm
    exact sub_eq_sub_iff_sub_eq_sub.mp h1.symm
  have hd0 : x⁺ - P x⁺ = 0 := by
    refine le_antisymm ?_ (sub_nonneg.mpr hp_le)
    calc x⁺ - P x⁺ ≤ x⁺ ⊓ x⁻ :=
          le_inf (sub_le_self x⁺ hp0) (hdiff ▸ sub_le_self x⁻ hn0)
      _ = 0 := posPart_inf_negPart_eq_zero x
  exact ⟨(sub_eq_zero.mp hd0).symm, (sub_eq_zero.mp (hdiff ▸ hd0)).symm⟩

/-- In a real Banach lattice with order-continuous norm, every principal band
`(principalBandProj hu).range` has weak*-sequentially compact dual closed unit ball. -/
theorem isSeqCompact_weakStarClosedBall_range_principalBandProj [CompleteSpace E]
    {u : E} (hu : 0 ≤ u) :
    IsSeqCompact (StrongDual.toWeakDual ''
      Metric.closedBall (0 : StrongDual ℝ ↥(principalBandProj hu).range) 1) := by
  let Bu := (principalBandProj hu).range
  let Q : E →L[ℝ] Bu := (principalBandProj hu).codRestrict Bu (LinearMap.mem_range_self _)
  let Ku : Set Bu := {b : Bu | (b : E) ∈ Set.Icc (-u) u}
  have hKu_conv : Convex ℝ Ku := (convex_Icc (-u) u).linear_preimage Bu.subtype
  have hKu_img : Ku = Q '' Set.Icc (-u) u := by
    ext b
    simp only [Ku, mem_ofPred_eq, mem_image]
    refine ⟨fun hb ↦ ⟨(b : E), hb, Subtype.ext (principalBandProj_eq_self_of_mem_Icc hu hb)⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    change principalBandProj hu y ∈ Set.Icc (-u) u
    rwa [principalBandProj_eq_self_of_mem_Icc hu hy]
  have hKu_cpt : IsCompact (toWeakSpace ℝ Bu '' Ku) := by
    have hmap : toWeakSpace ℝ Bu '' Ku =
        WeakSpace.map Q '' (toWeakSpace ℝ E '' Set.Icc (-u) u) := by
      rw [hKu_img, ← image_comp, ← image_comp]
      rfl
    rw [hmap]
    exact (isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm (-u) u).image
      (WeakSpace.map Q).continuous
  have hKu_dense : Dense (Submodule.span ℝ Ku : Set Bu) := by
    intro b
    let x : E := b.val
    have hx_eq : principalBandProj hu x = x := (mem_range_principalBandProj_iff hu).mp b.property
    obtain ⟨hxp, hxn⟩ := principalBandProj_posPart_negPart_of_eq_self hu hx_eq
    have hlim_p : Tendsto (fun m : ℕ ↦ x⁺ ⊓ (m + 1) • u) atTop (𝓝 x⁺) := by
      have h := (tendsto_principalBandProj_of_nonneg hu (posPart_nonneg x)).comp
        (tendsto_add_atTop_nat 1)
      rwa [hxp] at h
    have hlim_n : Tendsto (fun m : ℕ ↦ x⁻ ⊓ (m + 1) • u) atTop (𝓝 x⁻) := by
      have h := (tendsto_principalBandProj_of_nonneg hu (negPart_nonneg x)).comp
        (tendsto_add_atTop_nat 1)
      rwa [hxn] at h
    let y : ℕ → E := fun m ↦ (x⁺ ⊓ (m + 1) • u) - (x⁻ ⊓ (m + 1) • u)
    have hy_lim : Tendsto y atTop (𝓝 x) := by
      simpa [y, posPart_sub_negPart] using hlim_p.sub hlim_n
    have hz_mem : ∀ m : ℕ, ((m : ℝ) + 1)⁻¹ • y m ∈ Set.Icc (-u) u := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hp_le : x⁺ ⊓ (m + 1) • u ≤ ((m : ℝ) + 1) • u :=
        inf_le_right.trans_eq (by rw [← Nat.cast_smul_eq_nsmul ℝ]; push_cast; rfl)
      have hn_le : x⁻ ⊓ (m + 1) • u ≤ ((m : ℝ) + 1) • u :=
        inf_le_right.trans_eq (by rw [← Nat.cast_smul_eq_nsmul ℝ]; push_cast; rfl)
      have hp0 : 0 ≤ x⁺ ⊓ (m + 1) • u := le_inf (posPart_nonneg x) (nsmul_nonneg hu _)
      have hn0 : 0 ≤ x⁻ ⊓ (m + 1) • u := le_inf (negPart_nonneg x) (nsmul_nonneg hu _)
      have hy_upper : y m ≤ ((m : ℝ) + 1) • u := (sub_le_self _ hn0).trans hp_le
      have hy_lower : -(((m : ℝ) + 1) • u) ≤ y m := by
        rw [neg_le, neg_sub]; exact (sub_le_self _ hp0).trans hn_le
      exact ⟨by simpa [smul_neg, inv_smul_smul₀ hm_pos.ne'] using
          smul_le_smul_of_nonneg_left hy_lower (inv_nonneg.mpr hm_pos.le),
        by simpa [inv_smul_smul₀ hm_pos.ne'] using
          smul_le_smul_of_nonneg_left hy_upper (inv_nonneg.mpr hm_pos.le)⟩
    let seq : ℕ → Bu := fun m ↦
      ((m : ℝ) + 1) •
        (⟨((m : ℝ) + 1)⁻¹ • y m, (mem_range_principalBandProj_iff hu).mpr
          (principalBandProj_eq_self_of_mem_Icc hu (hz_mem m))⟩ : Bu)
    have hseq_mem : ∀ m, seq m ∈ (Submodule.span ℝ Ku : Set Bu) := fun m ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (hz_mem m))
    have hseq_lim : Tendsto seq atTop (𝓝 b) := by
      refine tendsto_subtype_rng.mpr (hy_lim.congr fun m ↦ ?_)
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      change y m = ((m : ℝ) + 1) • (((m : ℝ) + 1)⁻¹ • y m)
      rw [smul_inv_smul₀ hm_ne]
    exact mem_closure_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)
  exact isSeqCompact_weakStarClosedBall_of_weakCompact_dense_span hKu_conv hKu_cpt hKu_dense

/-- In a real Banach lattice with order-continuous norm, every principal band
`(principalBandProj hu).range` has the Gelfand–Phillips property. -/
theorem hasGelfandPhillipsProperty_range_principalBandProj [CompleteSpace E]
    {u : E} (hu : 0 ≤ u) :
    HasGelfandPhillipsProperty ↥(principalBandProj hu).range :=
  hasGelfandPhillipsProperty_of_isSeqCompact_weakStarClosedBall
    (isSeqCompact_weakStarClosedBall_range_principalBandProj hu)

end PrincipalBandRange

/-! ### 3. Discrete Order-Continuous Banach Lattices Have Norm-Compact Order Intervals -/

section DiscreteOrderIntervals

/-- Positive scalar multiples of discrete elements are discrete elements. -/
theorem IsDiscreteElement.smul {E : Type*} [AddCommGroup E] [PartialOrder E]
    [Module ℝ E] [PosSMulMono ℝ E] {a : E} (ha : IsDiscreteElement a)
    {c : ℝ} (hc : 0 < c) : IsDiscreteElement (c • a) := by
  have hca_pos : 0 < c • a := by
    refine lt_of_le_of_ne (smul_nonneg hc.le ha.1.le) fun h0 ↦
      ha.1.ne' ((smul_eq_zero.mp h0.symm).resolve_left hc.ne')
  refine ⟨hca_pos, fun x hx ↦ ?_⟩
  have hcx : c⁻¹ • x ∈ Set.Icc 0 a :=
    ⟨smul_nonneg (inv_nonneg.mpr hc.le) hx.1,
      (smul_le_smul_of_nonneg_left hx.2 (inv_nonneg.mpr hc.le)).trans_eq
        (inv_smul_smul₀ hc.ne' a)⟩
  obtain ⟨t, ht, htx⟩ := ha.2 hcx
  refine ⟨t, ht, ?_⟩
  calc x = c • (c⁻¹ • x) := (smul_inv_smul₀ hc.ne' x).symm
    _ = c • (t • a) := by rw [htx]
    _ = t • (c • a) := smul_comm c t a

private lemma eq_smul_of_isDiscreteElement_inf_ne_zero {E : Type*} [AddCommGroup E]
    [Lattice E] [Module ℝ E] {a e : E}
    (ha : IsDiscreteElement a) (he : IsDiscreteElement e) (hne : a ⊓ e ≠ 0) :
    ∃ c > (0 : ℝ), a = c • e := by
  obtain ⟨s, hs, hsa⟩ := ha.2 ⟨le_inf ha.1.le he.1.le, inf_le_left⟩
  obtain ⟨t, ht, hte⟩ := he.2 ⟨le_inf ha.1.le he.1.le, inf_le_right⟩
  have hs0 : s ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hsa)
  have ht0 : t ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hte)
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  refine ⟨t / s, div_pos ht_pos hs_pos, ?_⟩
  have heq : s • a = t • e := hsa.symm.trans hte
  calc a = s⁻¹ • (s • a) := (inv_smul_smul₀ hs0 a).symm
    _ = s⁻¹ • (t • e) := by rw [heq]
    _ = (t / s) • e := by rw [smul_smul, div_eq_inv_mul]

section DiscretePrincipalBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

/-- The principal band `(principalBandProj ha.1.le).range` generated by a discrete element `a`
equals its one-dimensional span `ℝ ∙ a`. -/
theorem range_principalBandProj_of_isDiscreteElement {a : E} (ha : IsDiscreteElement a) :
    (principalBandProj ha.1.le).range = ℝ ∙ a := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr
    ⟨a, principalBandProj_self ha.1.le⟩))
  have hclosed : IsClosed ((ℝ ∙ a : Submodule ℝ E) : Set E) :=
    Submodule.isClosed_of_finiteDimensional (ℝ ∙ a)
  have hcone : ∀ ⦃z : E⦄, 0 ≤ z → principalBandProj ha.1.le z ∈ ℝ ∙ a := fun z hz ↦ by
    refine hclosed.mem_of_tendsto (tendsto_principalBandProj_of_nonneg ha.1.le hz)
      (Eventually.of_forall fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [inf_eq_right.mpr hz]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hna : IsDiscreteElement ((n : ℝ) • a) := ha.smul hn_pos
      have hmem : z ⊓ n • a ∈ Set.Icc 0 ((n : ℝ) • a) :=
        ⟨le_inf hz (nsmul_nonneg ha.1.le n),
          inf_le_right.trans_eq (Nat.cast_smul_eq_nsmul ℝ n a).symm⟩
      obtain ⟨t, _, htz⟩ := hna.2 hmem
      rw [htz, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨t * (n : ℝ), rfl⟩
  rintro _ ⟨x, rfl⟩
  rw [← posPart_sub_negPart x, map_sub]
  exact (ℝ ∙ a).sub_mem (hcone (posPart_nonneg x)) (hcone (negPart_nonneg x))

private lemma principalBandProj_finset_sum_of_pairwise_disj {ι : Type*} (F : Finset ι)
    {f : ι → E} (hf : ∀ i, 0 ≤ f i) (hdisj : Pairwise fun i j ↦ f i ⊓ f j = 0) (x : E) :
    principalBandProj (Finset.sum_nonneg (s := F) fun i _ ↦ hf i) x =
      ∑ i ∈ F, principalBandProj (hf i) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h0 := principalBandProj_eq_zero_of_eq_zero
      (Finset.sum_nonneg (s := (∅ : Finset ι)) fun i _ ↦ hf i) Finset.sum_empty
    simpa using congrArg (fun T : E →L[ℝ] E ↦ T x) h0
  | insert a G haG ih =>
    have ha_sum_disj : f a ⊓ ∑ i ∈ G, f i = 0 :=
      inf_finset_sum_eq_zero_of_disj G (hf a) (fun i _ ↦ hf i) fun i hi ↦
        hdisj (fun h ↦ haG (h ▸ hi))
    have hcast : principalBandProj (Finset.sum_nonneg (s := insert a G) fun i _ ↦ hf i) =
        principalBandProj (add_nonneg (hf a) (Finset.sum_nonneg (s := G) fun i _ ↦ hf i)) := by
      congr 1; exact Finset.sum_insert haG
    have hadd := principalBandProj_add_of_inf_eq_zero (hf a)
      (Finset.sum_nonneg (s := G) fun i _ ↦ hf i) ha_sum_disj
    have happ := congrArg (fun T : E →L[ℝ] E ↦ T x) (hcast.trans hadd)
    change _ = principalBandProj (hf a) x +
      principalBandProj (Finset.sum_nonneg (s := G) fun i _ ↦ hf i) x at happ
    rw [happ, ih, Finset.sum_insert haG]

/-- **Norm-compactness of order intervals in discrete order-continuous Banach lattices**
(`thm:blo-db-discrete-compact-icc`): if `E` is a discrete real Banach lattice with order-continuous
norm, then every order interval `Set.Icc a b ⊆ E` is norm-compact. -/
theorem isCompact_Icc_of_isDiscreteBanachLattice_of_hasOrderContinuousNorm
    [CompleteSpace E] [IsDiscreteBanachLattice E] (a b : E) :
    IsCompact (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · suffices h0 : ∀ u : E, 0 ≤ u → IsCompact (Set.Icc 0 u) by
      have htrans : Set.Icc a b = (a + ·) '' Set.Icc 0 (b - a) := by
        ext x; simp only [mem_Icc, mem_image]
        constructor
        · rintro ⟨hax, hxb⟩
          exact ⟨x - a, ⟨sub_nonneg.mpr hax, sub_le_sub_right hxb a⟩, add_sub_cancel a x⟩
        · rintro ⟨y, ⟨hy0, hyba⟩, rfl⟩
          exact ⟨le_add_of_nonneg_right hy0, add_le_of_le_sub_left hyba⟩
      rw [htrans]
      exact (h0 (b - a) (sub_nonneg.mpr hab)).image (continuous_const_add a)
    intro u hu
    rw [← isClosed_Icc.closure_eq]
    let D : Set E := {e : E | IsDiscreteElement e ∧ ‖e‖ = 1}
    let 𝒞 : Set (Set E) := {A : Set E | A ⊆ D ∧ A.Pairwise fun x y ↦ x ⊓ y = 0}
    obtain ⟨𝒜, hmax⟩ := zorn_subset 𝒞 fun c hc hchain ↦ by
      refine ⟨⋃₀ c, ⟨fun x ⟨A, hAc, hxA⟩ ↦ (hc hAc).1 hxA, ?_⟩,
        fun A hAc ↦ subset_sUnion_of_mem hAc⟩
      intro x ⟨A₁, hA₁c, hx₁⟩ y ⟨A₂, hA₂c, hy₂⟩ hxy
      rcases hchain.total hA₁c hA₂c with h12 | h21
      · exact (hc hA₂c).2 (h12 hx₁) hy₂ hxy
      · exact (hc hA₁c).2 hx₁ (h21 hy₂) hxy
    have h𝒜_D : 𝒜 ⊆ D := hmax.prop.1
    have h𝒜_disj : 𝒜.Pairwise fun x y ↦ x ⊓ y = 0 := hmax.prop.2
    have he0 : ∀ e : 𝒜, 0 ≤ (e : E) := fun e ↦ (h𝒜_D e.property).1.1.le
    have he_disj : Pairwise fun e₁ e₂ : 𝒜 ↦ (e₁ : E) ⊓ (e₂ : E) = 0 :=
      fun e₁ e₂ hne ↦ h𝒜_disj e₁.property e₂.property (Subtype.coe_ne_coe.mpr hne)
    let projF : Finset 𝒜 → E →L[ℝ] E :=
      fun F ↦ principalBandProj (Finset.sum_nonneg (s := F) fun e _ ↦ he0 e)
    have hprojF_apply (F : Finset 𝒜) (x : E) :
        projF F x = ∑ e ∈ F, principalBandProj (he0 e) x := by
      dsimp only [projF]
      exact principalBandProj_finset_sum_of_pairwise_disj F he0 he_disj x
    have hprojF_mono {F₁ F₂ : Finset 𝒜} (hsub : F₁ ⊆ F₂) : projF F₁ u ≤ projF F₂ u := by
      rw [hprojF_apply, hprojF_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
        principalBandProj_nonneg (he0 e) hu
    let S : Set E := range fun F : Finset 𝒜 ↦ projF F u
    have hSne : S.Nonempty := ⟨projF ∅ u, ∅, rfl⟩
    have hS0 : ∀ y ∈ S, 0 ≤ y := by
      rintro _ ⟨F, rfl⟩; exact principalBandProj_nonneg _ hu
    have hSdir : DirectedOn (· ≤ ·) S := by
      classical
      rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
      exact ⟨projF (F₁ ∪ F₂) u, ⟨F₁ ∪ F₂, rfl⟩,
        hprojF_mono Finset.subset_union_left, hprojF_mono Finset.subset_union_right⟩
    have hSbdd : BddAbove S := ⟨u, by rintro _ ⟨F, rfl⟩; exact principalBandProj_le _ hu⟩
    obtain ⟨v, hv_lim⟩ := HasOrderContinuousNorm.exists_tendsto hSne hS0 hSdir hSbdd
    have : Nonempty S := hSne.to_subtype
    have : IsDirectedOrder S := ⟨fun a b ↦ by
      obtain ⟨c, hc, hac, hbc⟩ := hSdir a.val a.property b.val b.property
      exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
    have hv_lub : IsLUB S v := by
      have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : S → E)) (fun _ _ h ↦ h) hv_lim
      rwa [Subtype.range_coe] at h1
    have hvu : v ≤ u := hv_lub.2 fun _ ⟨F, hy⟩ ↦ hy ▸ principalBandProj_le _ hu
    have hv_eq_u : v = u := by
      by_contra hne
      have huv_pos : 0 < u - v :=
        lt_of_le_of_ne (sub_nonneg.mpr hvu) (sub_ne_zero.mpr (Ne.symm hne)).symm
      obtain ⟨a₀, ha₀, ha₀_le⟩ := IsDiscreteBanachLattice.exists_isDiscreteElement_le huv_pos
      have hnot_all_disj : ∃ e₀ ∈ 𝒜, a₀ ⊓ e₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have ha₀_norm_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀.1.ne'
        let e' : E := ‖a₀‖⁻¹ • a₀
        have he'D : e' ∈ D := by
          refine ⟨ha₀.smul (inv_pos.mpr ha₀_norm_pos), ?_⟩
          dsimp [e']
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha₀_norm_pos),
            inv_mul_cancel₀ ha₀_norm_pos.ne']
        have he'_disj : ∀ e ∈ 𝒜, e' ⊓ e = 0 := fun e he ↦ by
          let M : ℝ := max ‖a₀‖⁻¹ 1
          have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          have hle_e : e ≤ M • e := by
            simpa only [one_smul] using
              smul_le_smul_of_nonneg_right (le_max_right ‖a₀‖⁻¹ 1) (h𝒜_D he).1.1.le
          refine le_antisymm ?_ (le_inf he'D.1.1.le (h𝒜_D he).1.1.le)
          calc e' ⊓ e ≤ (M • a₀) ⊓ (M • e) :=
                inf_le_inf (smul_le_smul_of_nonneg_right (le_max_left _ _) ha₀.1.le) hle_e
            _ = M • (a₀ ⊓ e) := ((OrderIso.smulRight (β := E) hM).map_inf a₀ e).symm
            _ = 0 := by rw [hall e he, smul_zero]
        have hins_mem : insert e' 𝒜 ∈ 𝒞 := by
          refine ⟨insert_subset he'D h𝒜_D, ?_⟩
          intro x hx y hy hxy
          rcases hx with rfl | hx𝒜 <;> rcases hy with rfl | hy𝒜
          · exact (hxy rfl).elim
          · exact he'_disj y hy𝒜
          · rw [inf_comm]; exact he'_disj x hx𝒜
          · exact h𝒜_disj hx𝒜 hy𝒜 hxy
        have he'𝒜 : e' ∈ 𝒜 := hmax.eq_of_subset hins_mem (subset_insert e' 𝒜) ▸ mem_insert e' 𝒜
        have h0 := hall e' he'𝒜
        let m : ℝ := min 1 ‖a₀‖⁻¹
        have hm : 0 < m := lt_min zero_lt_one (inv_pos.mpr ha₀_norm_pos)
        have hma₀ : m • a₀ ≤ a₀ ⊓ e' := le_inf
          ((smul_le_smul_of_nonneg_right (min_le_left _ _) ha₀.1.le).trans_eq (one_smul _ _))
          (smul_le_smul_of_nonneg_right (min_le_right _ _) ha₀.1.le)
        have hm0 : m • a₀ = 0 := le_antisymm (hma₀.trans_eq h0) (smul_nonneg hm.le ha₀.1.le)
        exact ha₀.1.ne' ((smul_eq_zero.mp hm0).resolve_left hm.ne')
      obtain ⟨e₀, he₀𝒜, hne_inf⟩ := hnot_all_disj
      obtain ⟨c, _, ha₀_eq⟩ :=
        eq_smul_of_isDiscreteElement_inf_ne_zero ha₀ (h𝒜_D he₀𝒜).1 hne_inf
      let e₀_sub : 𝒜 := ⟨e₀, he₀𝒜⟩
      have hPe₀_le_v : principalBandProj (he0 e₀_sub) u ≤ v := by
        have hmem : projF {e₀_sub} u ∈ S := ⟨{e₀_sub}, rfl⟩
        have heq : projF {e₀_sub} u = principalBandProj (he0 e₀_sub) u := by
          rw [hprojF_apply, Finset.sum_singleton]
        exact heq ▸ hv_lub.1 hmem
      have ha₀_le_diff : a₀ ≤ u - principalBandProj (he0 e₀_sub) u :=
        ha₀_le.trans (sub_le_sub_left hPe₀_le_v u)
      have hPa₀ : principalBandProj (he0 e₀_sub) a₀ = a₀ := by
        rw [ha₀_eq, map_smul, principalBandProj_self (he0 e₀_sub)]
      have hPa₀_le : principalBandProj (he0 e₀_sub) a₀ ≤ 0 := by
        have hdiff0 : 0 ≤ (u - principalBandProj (he0 e₀_sub) u) - a₀ :=
          sub_nonneg.mpr ha₀_le_diff
        have h1 := principalBandProj_nonneg (he0 e₀_sub) hdiff0
        rw [map_sub, map_sub, principalBandProj_idem, sub_self, zero_sub] at h1
        exact neg_nonneg.mp h1
      exact not_le_of_gt ha₀.1 (hPa₀ ▸ hPa₀_le)
    rw [hv_eq_u] at hv_lim
    refine isCompact_closure_of_forall_subset_add_closedBall fun ε hε ↦ ?_
    obtain ⟨⟨_, F, rfl⟩, hdist⟩ :=
      eventually_atTop.mp ((Metric.tendsto_nhds.mp hv_lim) ε hε)
    have hnorm_u : ‖u - projF F u‖ ≤ ε := by
      have h1 := hdist ⟨projF F u, F, rfl⟩ le_rfl
      rw [dist_eq_norm, norm_sub_rev] at h1
      exact h1.le
    refine ⟨projF F '' Set.Icc 0 u, ?_, fun x hx ↦ ?_⟩
    · let V : Submodule ℝ E := Submodule.span ℝ ((Subtype.val : 𝒜 → E) '' (F : Set 𝒜))
      have : FiniteDimensional ℝ V :=
        FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image _)
      have hsub_V : projF F '' Set.Icc 0 u ⊆ (V : Set E) := by
        rintro _ ⟨x, _, rfl⟩
        rw [hprojF_apply]
        refine V.sum_mem fun e heF ↦ ?_
        have hmem_e : principalBandProj (he0 e) x ∈ ℝ ∙ (e : E) := by
          rw [← range_principalBandProj_of_isDiscreteElement (h𝒜_D e.property).1]
          exact LinearMap.mem_range_self _ x
        exact Submodule.span_mono
          (singleton_subset_iff.mpr (mem_image_of_mem Subtype.val (Finset.mem_coe.mpr heF)))
          hmem_e
      let KW : Set V := V.subtype ⁻¹' (projF F '' Set.Icc 0 u)
      have hPF_bdd : Bornology.IsBounded (projF F '' Set.Icc 0 u) :=
        (projF F).lipschitzWith.isBounded_image <| isBounded_iff_forall_norm_le.mpr ⟨‖u‖,
          fun y hy ↦ norm_le_norm_of_nonneg_of_le hy.1 hy.2⟩
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hPF_bdd
      have hKW_sub : KW ⊆ Metric.closedBall (0 : V) C := fun z hz ↦
        mem_closedBall_zero_iff.mpr (hC z.val hz)
      have hKW_cpt : IsCompact (closure KW) :=
        (ProperSpace.isCompact_closedBall (0 : V) C).of_isClosed_subset isClosed_closure
          (closure_minimal hKW_sub isClosed_closedBall)
      have himg : projF F '' Set.Icc 0 u = V.subtypeL '' KW := by
        ext z; simp only [KW, mem_image, mem_preimage]
        constructor
        · intro hz; exact ⟨⟨z, hsub_V hz⟩, hz, rfl⟩
        · rintro ⟨w, hw, rfl⟩; exact hw
      rw [himg]
      exact (hKW_cpt.image V.subtypeL.continuous).of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono subset_closure)
          (hKW_cpt.image V.subtypeL.continuous).isClosed)
    · refine ⟨projF F x, mem_image_of_mem (projF F) hx, x - projF F x,
        mem_closedBall_zero_iff.mpr ?_, add_sub_cancel _ _⟩
      have hx_nonneg : 0 ≤ x - projF F x :=
        sub_nonneg.mpr (principalBandProj_le _ hx.1)
      have hx_le : x - projF F x ≤ u - projF F u := by
        have hux : 0 ≤ (u - x) - projF F (u - x) :=
          sub_nonneg.mpr (principalBandProj_le _ (sub_nonneg.mpr hx.2))
        rw [map_sub] at hux
        exact sub_nonneg.mp (by convert hux using 1; abel)
      exact (norm_le_norm_of_nonneg_of_le hx_nonneg hx_le).trans hnorm_u
  · rw [Icc_eq_empty hab]
    exact isCompact_empty

end DiscretePrincipalBand

end DiscreteOrderIntervals

/-! ### 4. Normalized Disjoint Sequences in Infinite-Dimensional Order-Continuous Lattices -/

section InfiniteDimensionalDisjointSeq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

private lemma inf_eq_zero_of_principalBandProj_eq_zero {s y : E} (hs : 0 ≤ s) (hy : 0 ≤ y)
    (hPy : principalBandProj hs y = 0) : y ⊓ s = 0 := by
  refine le_antisymm ?_ (le_inf hy hs)
  have hle : y ⊓ 1 • s ≤ principalBandProj hs y :=
    ge_of_tendsto (tendsto_principalBandProj_of_nonneg hs hy) <|
      eventually_atTop.mpr ⟨1, fun n hn ↦ inf_le_inf_left y (nsmul_le_nsmul_left hs hn)⟩
  simpa [hPy] using hle

private lemma abs_sub_principalBandProj_inf_eq_zero {s : E} (hs : 0 ≤ s) (z : E) :
    |z - principalBandProj hs z| ⊓ s = 0 := by
  let P := principalBandProj hs
  let w := z - P z
  have hPw : P w = 0 := by dsimp [w, P]; rw [map_sub, principalBandProj_idem, sub_self]
  have hPwp_eq : P w⁺ = P w⁻ := sub_eq_zero.mp <| by
    rw [← map_sub, posPart_sub_negPart]; exact hPw
  have hPwp0 : P w⁺ = 0 := le_antisymm
    ((le_inf (principalBandProj_le hs (posPart_nonneg w))
      (hPwp_eq ▸ principalBandProj_le hs (negPart_nonneg w))).trans_eq
        (posPart_inf_negPart_eq_zero w))
    (principalBandProj_nonneg hs (posPart_nonneg w))
  have hPabs : P |w| = 0 := by
    rw [← posPart_add_negPart w, map_add, ← hPwp_eq, hPwp0, add_zero]
  exact inf_eq_zero_of_principalBandProj_eq_zero hs (abs_nonneg w) hPabs

private lemma exists_strictPos_disjoint_split_of_not_isDiscreteElement {w : E}
    (hw : 0 < w) (hnot : ¬ IsDiscreteElement w) :
    ∃ c : E, IsComponent w c ∧ 0 < c ∧ 0 < w - c := by
  have hex_y : ∃ y ∈ Set.Icc 0 w, ∀ t : ℝ, y ≠ t • w := by
    by_contra hall
    push Not at hall
    refine hnot ⟨hw, fun y hy ↦ ?_⟩
    obtain ⟨t, rfl⟩ := hall y hy
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra ht0
      push Not at ht0
      have hnt_pos : 0 < -t := neg_pos.mpr ht0
      have h0 : (-t) • w = 0 := le_antisymm
        (by have h := hy.1; rw [show t • w = -((-t) • w) by simp] at h; exact neg_nonneg.mp h)
        (smul_nonneg hnt_pos.le hw.le)
      exact hw.ne' ((smul_eq_zero.mp h0).resolve_left hnt_pos.ne')
    · by_contra ht1
      push Not at ht1
      have ht_pos : 0 < t - 1 := sub_pos.mpr ht1
      have h0 : (t - 1) • w = 0 := le_antisymm
        (by rw [sub_smul, one_smul]; exact sub_nonpos.mpr hy.2)
        (smul_nonneg ht_pos.le hw.le)
      exact hw.ne' ((smul_eq_zero.mp h0).resolve_left ht_pos.ne')
  obtain ⟨y, hy, hy_ne⟩ := hex_y
  let S : Set ℝ := {s : ℝ | s • w ≤ y}
  let T : Set ℝ := {s : ℝ | y ≤ s • w}
  have h0S : (0 : ℝ) ∈ S := by simp [S, hy.1]
  have h1T : (1 : ℝ) ∈ T := by simp [T, hy.2]
  have hS_bdd : BddAbove S := ⟨1, fun s hs ↦ by
    by_contra hs1; push Not at hs1
    have hpos : 0 < s - 1 := sub_pos.mpr hs1
    have h0 : (s - 1) • w = 0 := le_antisymm
      (by rw [sub_smul, one_smul]; exact sub_nonpos.mpr (hs.trans hy.2))
      (smul_nonneg hpos.le hw.le)
    exact hw.ne' ((smul_eq_zero.mp h0).resolve_left hpos.ne')⟩
  have hT_bdd : BddBelow T := ⟨0, fun s hs ↦ by
    by_contra hs0; push Not at hs0
    have hpos : 0 < -s := neg_pos.mpr hs0
    have h0 : (-s) • w = 0 := le_antisymm
      (by have h := hy.1.trans hs; rw [show s • w = -((-s) • w) by simp] at h
          exact neg_nonneg.mp h)
      (smul_nonneg hpos.le hw.le)
    exact hw.ne' ((smul_eq_zero.mp h0).resolve_left hpos.ne')⟩
  have hS_cl : IsClosed S := isClosed_le (continuous_id.smul continuous_const) continuous_const
  have hT_cl : IsClosed T := isClosed_le continuous_const (continuous_id.smul continuous_const)
  let α : ℝ := sSup S
  let β : ℝ := sInf T
  have hαS : α • w ≤ y := hS_cl.csSup_mem ⟨0, h0S⟩ hS_bdd
  have hβT : y ≤ β • w := hT_cl.csInf_mem ⟨1, h1T⟩ hT_bdd
  have hα_lt_β : α < β := by
    refine lt_of_le_of_ne ?_ fun h_eq ↦ hy_ne α (le_antisymm (hβT.trans_eq (h_eq ▸ rfl)) hαS)
    by_contra hgt; push Not at hgt
    exact hy_ne α (le_antisymm (hβT.trans (smul_le_smul_of_nonneg_right hgt.le hw.le)) hαS)
  let t : ℝ := (α + β) / 2
  have ht_def : t = (α + β) / 2 := rfl
  have ht0 : 0 < t := by
    have hα0 : 0 ≤ α := le_csSup hS_bdd h0S
    linarith
  have ht1 : t < 1 := by
    have hβ1 : β ≤ 1 := csInf_le hT_bdd h1T
    linarith
  let a : E := (y - t • w)⁺
  let b : E := (y - t • w)⁻
  have ha_pos : 0 < a := by
    refine lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦ ?_
    have hy_le : y ≤ t • w := sub_nonpos.mp ((le_posPart (y - t • w)).trans_eq h0.symm)
    have hβ_le : β ≤ t := csInf_le hT_bdd hy_le
    linarith
  have hb_pos : 0 < b := by
    refine lt_of_le_of_ne (negPart_nonneg _) fun h0 ↦ ?_
    have htw_le : t • w ≤ y :=
      sub_nonpos.mp ((show t • w - y ≤ b from (neg_sub y (t • w)) ▸ le_posPart _).trans_eq h0.symm)
    have ht_le : t ≤ α := le_csSup hS_bdd htw_le
    linarith
  have ha_le_w : a ≤ w := sup_le ((sub_le_self y (smul_nonneg ht0.le hw.le)).trans hy.2) hw.le
  have hb_le_w : b ≤ w := sup_le
    ((neg_sub y (t • w)).le.trans ((sub_le_self _ hy.1).trans
      ((smul_le_smul_of_nonneg_right ht1.le hw.le).trans_eq (one_smul _ _)))) hw.le
  let c : E := principalBandProj ha_pos.le w
  have hc0 : 0 ≤ c := principalBandProj_nonneg ha_pos.le hw.le
  have hcw : c ≤ w := principalBandProj_le ha_pos.le hw.le
  have hPa_wc : principalBandProj ha_pos.le (w - c) = 0 := by
    dsimp [c]; rw [map_sub, principalBandProj_idem, sub_self]
  have hwc_a : (w - c) ⊓ a = 0 :=
    inf_eq_zero_of_principalBandProj_eq_zero ha_pos.le (sub_nonneg.mpr hcw) hPa_wc
  have hc_comp : IsComponent w c := by
    refine ⟨hc0, hcw, ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ (w ⊓ n • a) ⊓ (w - c)) atTop (𝓝 (c ⊓ (w - c))) :=
      ((continuous_id.inf continuous_const).tendsto c).comp
        (tendsto_principalBandProj_of_nonneg ha_pos.le hw.le)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ ?_)
    symm
    refine le_antisymm ?_ (le_inf (le_inf hw.le (nsmul_nonneg ha_pos.le n)) (sub_nonneg.mpr hcw))
    calc (w ⊓ n • a) ⊓ (w - c) ≤ (n • a) ⊓ (w - c) := inf_le_inf_right _ inf_le_right
      _ = (w - c) ⊓ n • a := inf_comm _ _
      _ = 0 := inf_nsmul_eq_zero (sub_nonneg.mpr hcw) ha_pos.le hwc_a n
  have hc_pos : 0 < c := by
    refine ha_pos.trans_le ?_
    have h1 := principalBandProj_nonneg ha_pos.le (sub_nonneg.mpr ha_le_w)
    rw [map_sub, principalBandProj_self ha_pos.le] at h1
    exact sub_nonneg.mp h1
  have hwc_pos : 0 < w - c := by
    refine hb_pos.trans_le ?_
    have hPb : principalBandProj ha_pos.le b = 0 :=
      principalBandProj_eq_zero_of_inf_eq_zero ha_pos.le hb_pos.le
        (inf_comm a b ▸ posPart_inf_negPart_eq_zero (y - t • w))
    have hc_eq : c = principalBandProj ha_pos.le (w - b) := by
      have hw_split : w = b + (w - b) := (add_sub_cancel b w).symm
      dsimp [c]; conv_lhs => rw [hw_split]
      rw [map_add, hPb, zero_add]
    have hc_le_wb : c ≤ w - b := hc_eq ▸ principalBandProj_le ha_pos.le (sub_nonneg.mpr hb_le_w)
    exact le_sub_comm.mp hc_le_wb
  exact ⟨c, hc_comp, hc_pos, hwc_pos⟩

/-- **Normalized disjoint sequence in infinite-dimensional order-continuous normed Riesz spaces**:
if `E` has order-continuous norm and is not finite-dimensional over `ℝ`, then `E` contains a
sequence `x : ℕ → E` of nonnegative norm-one pairwise disjoint elements. -/
theorem exists_isDisjointSeq_norm_eq_one_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ x : ℕ → E, (∀ n, 0 ≤ x n) ∧ (∀ n, ‖x n‖ = 1) ∧ IsDisjointSeq x := by
  classical
  by_cases hall_fd : ∀ ⦃u : E⦄ (hu : 0 ≤ u),
      FiniteDimensional ℝ (principalBandProj hu).range
  · have hstep (F : Finset E) :
        ∃ v : E, 0 ≤ v ∧ ‖v‖ = 1 ∧ v ⊓ ∑ a ∈ F, |a| = 0 := by
      let s : E := ∑ a ∈ F, |a|
      have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have : FiniteDimensional ℝ (principalBandProj hs).range := hall_fd hs
      have hne_top : (principalBandProj hs).range ≠ ⊤ := fun htop ↦
        hinf <| Module.Finite.equiv (htop ▸ Submodule.topEquiv)
      have hex_z : ∃ z : E, z ∉ (principalBandProj hs).range := by
        by_contra hall; push Not at hall
        exact hne_top (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨z, hz⟩ := hex_z
      have hzne : z - principalBandProj hs z ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hz ((mem_range_principalBandProj_iff hs).mpr heq.symm)
      let y : E := |z - principalBandProj hs z|
      have hy_norm : 0 < ‖y‖ := by rw [norm_abs_eq_norm]; exact norm_pos_iff.mpr hzne
      have hy_disj : y ⊓ s = 0 := abs_sub_principalBandProj_inf_eq_zero hs z
      refine ⟨‖y‖⁻¹ • y, smul_nonneg (inv_nonneg.mpr hy_norm.le) (abs_nonneg _), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_norm),
          inv_mul_cancel₀ hy_norm.ne']
      · let M : ℝ := max ‖y‖⁻¹ 1
        have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hle_s : s ≤ M • s := by
          simpa only [one_smul] using smul_le_smul_of_nonneg_right (le_max_right ‖y‖⁻¹ 1) hs
        refine le_antisymm ?_
          (le_inf (smul_nonneg (inv_nonneg.mpr hy_norm.le) (abs_nonneg _)) hs)
        calc (‖y‖⁻¹ • y) ⊓ s ≤ (M • y) ⊓ (M • s) :=
              inf_le_inf (smul_le_smul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) hle_s
          _ = M • (y ⊓ s) := ((OrderIso.smulRight (β := E) hM).map_inf y s).symm
          _ = 0 := by rw [hy_disj, smul_zero]
    choose nxt hnxt0 hnxt_norm hnxt_disj using hstep
    let S : ℕ → Finset E := Nat.rec ∅ fun _ F ↦ insert (nxt F) F
    have hS_mono : Monotone S := monotone_nat_of_le_succ fun _ ↦ Finset.subset_insert _ _
    let x : ℕ → E := fun n ↦ nxt (S n)
    refine ⟨x, fun n ↦ hnxt0 (S n), fun n ↦ hnxt_norm (S n), ?_⟩
    suffices hlt : ∀ {m n : ℕ}, m < n → x m ⊓ x n = 0 by
      intro m n hmn
      rw [abs_of_nonneg (hnxt0 _), abs_of_nonneg (hnxt0 _)]
      rcases lt_trichotomy m n with h | rfl | h
      · exact hlt h
      · exact (hmn rfl).elim
      · rw [inf_comm]; exact hlt h
    intro m n hmn
    have hmem : x m ∈ S n :=
      hS_mono (Nat.succ_le_of_lt hmn) (Finset.mem_insert_self _ _)
    have hle : x m ≤ ∑ a ∈ S n, |a| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hmem)
    rw [inf_comm]
    exact le_antisymm ((inf_le_inf_left (x n) hle).trans_eq (hnxt_disj (S n)))
      (le_inf (hnxt0 _) (hnxt0 _))
  · push Not at hall_fd
    obtain ⟨u₀, hu₀, hinf_u₀⟩ := hall_fd
    have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀ fun h0 ↦ hinf_u₀ <| by
      have : Subsingleton ↥(principalBandProj hu₀).range := ⟨fun a b ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := a.property
        obtain ⟨y, hy⟩ := b.property
        have hP0 := principalBandProj_eq_zero_of_eq_zero hu₀ h0.symm
        have ha0 : a.val = 0 := hx.symm.trans (congrArg (fun T : E →L[ℝ] E ↦ T x) hP0)
        have hb0 : b.val = 0 := hy.symm.trans (congrArg (fun T : E →L[ℝ] E ↦ T y) hP0)
        exact ha0.trans hb0.symm⟩
      infer_instance
    let W : Type _ := {w : E // ∃ hw : 0 < w,
      ¬ FiniteDimensional ℝ (principalBandProj hw.le).range}
    have hsplit_W (st : W) :
        ∃ (d : E) (st' : W), 0 < d ∧ d ≤ st.val ∧ st'.val ≤ st.val ∧ d ⊓ st'.val = 0 := by
      obtain ⟨hw, hinf_w⟩ := st.property
      have hnot_disc : ¬ IsDiscreteElement st.val := fun hdisc ↦ hinf_w <| by
        rw [range_principalBandProj_of_isDiscreteElement hdisc]
        infer_instance
      obtain ⟨c, hc_comp, hc_pos, hwc_pos⟩ :=
        exists_strictPos_disjoint_split_of_not_isDiscreteElement hw hnot_disc
      have hnot_both_fd : ¬ (FiniteDimensional ℝ (principalBandProj hc_pos.le).range ∧
          FiniteDimensional ℝ (principalBandProj hwc_pos.le).range) := by
        rintro ⟨hfd_c, hfd_wc⟩
        let Uc := (principalBandProj hc_pos.le).range
        let Uwc := (principalBandProj hwc_pos.le).range
        have hle : (principalBandProj hw.le).range ≤ Uc ⊔ Uwc := by
          rintro _ ⟨z, rfl⟩
          have hsplit := congrArg (fun T : E →L[ℝ] E ↦ T z)
            (principalBandProj_split_of_isComponent hw.le hc_comp)
          change principalBandProj hw.le z =
            principalBandProj hc_pos.le z + principalBandProj hwc_pos.le z at hsplit
          change principalBandProj hw.le z ∈ Uc ⊔ Uwc
          rw [hsplit]
          exact Submodule.add_mem_sup (LinearMap.mem_range_self _ z)
            (LinearMap.mem_range_self _ z)
        let addMap : (Uc × Uwc) →ₗ[ℝ] ↥(Uc ⊔ Uwc) :=
          { toFun := fun p ↦ ⟨p.1.val + p.2.val, Submodule.add_mem_sup p.1.property p.2.property⟩
            map_add' := fun _ _ ↦ Subtype.ext (add_add_add_comm _ _ _ _)
            map_smul' := fun r p ↦ Subtype.ext (smul_add r p.1.val p.2.val).symm }
        have hsurj : Function.Surjective addMap := fun ⟨y, hy⟩ ↦ by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        have : FiniteDimensional ℝ ↥(Uc ⊔ Uwc) := Module.Finite.of_surjective addMap hsurj
        exact hinf_w (Module.Finite.of_injective (Submodule.inclusion hle)
          (Submodule.inclusion_injective hle))
      by_cases hfd_c : FiniteDimensional ℝ (principalBandProj hc_pos.le).range
      · have hinf_wc : ¬ FiniteDimensional ℝ (principalBandProj hwc_pos.le).range :=
          fun h ↦ hnot_both_fd ⟨hfd_c, h⟩
        exact ⟨c, ⟨st.val - c, hwc_pos, hinf_wc⟩, hc_pos, hc_comp.2.1,
          sub_le_self st.val hc_pos.le, hc_comp.2.2⟩
      · exact ⟨st.val - c, ⟨c, hc_pos, hfd_c⟩, hwc_pos, sub_le_self st.val hc_pos.le,
          hc_comp.2.1, inf_comm c (st.val - c) ▸ hc_comp.2.2⟩
    choose d_of nxtW hd_pos hd_le hnxtW_le hdisj_step using hsplit_W
    let seqW : ℕ → W := Nat.rec ⟨u₀, hu₀_pos, hinf_u₀⟩ fun _ st ↦ nxtW st
    have hseqW_anti : Antitone (fun n ↦ (seqW n).val) :=
      antitone_nat_of_succ_le fun n ↦ hnxtW_le (seqW n)
    let raw : ℕ → E := fun n ↦ d_of (seqW n)
    let x : ℕ → E := fun n ↦ ‖raw n‖⁻¹ • raw n
    have hraw_norm : ∀ n, 0 < ‖raw n‖ := fun n ↦ norm_pos_iff.mpr (hd_pos (seqW n)).ne'
    have hx0 : ∀ n, 0 ≤ x n := fun n ↦
      smul_nonneg (inv_nonneg.mpr (hraw_norm n).le) (hd_pos (seqW n)).le
    refine ⟨x, hx0, fun n ↦ ?_, ?_⟩
    · dsimp [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hraw_norm n)),
        inv_mul_cancel₀ (hraw_norm n).ne']
    · suffices hlt : ∀ {m n : ℕ}, m < n → x m ⊓ x n = 0 by
        intro m n hmn
        rw [abs_of_nonneg (hx0 m), abs_of_nonneg (hx0 n)]
        rcases lt_trichotomy m n with h | rfl | h
        · exact hlt h
        · exact (hmn rfl).elim
        · rw [inf_comm]; exact hlt h
      intro m n hmn
      have hraw_disj : raw m ⊓ raw n = 0 := by
        have hn_le : raw n ≤ (nxtW (seqW m)).val :=
          (hd_le (seqW n)).trans (hseqW_anti (Nat.succ_le_of_lt hmn))
        exact le_antisymm
          ((inf_le_inf_left (raw m) hn_le).trans_eq (hdisj_step (seqW m)))
          (le_inf (hd_pos _).le (hd_pos _).le)
      let M : ℝ := max ‖raw m‖⁻¹ ‖raw n‖⁻¹
      have hM : 0 < M := lt_of_lt_of_le (inv_pos.mpr (hraw_norm m)) (le_max_left _ _)
      refine le_antisymm ?_ (le_inf (hx0 m) (hx0 n))
      calc x m ⊓ x n ≤ (M • raw m) ⊓ (M • raw n) :=
            inf_le_inf (smul_le_smul_of_nonneg_right (le_max_left _ _) (hd_pos _).le)
              (smul_le_smul_of_nonneg_right (le_max_right _ _) (hd_pos _).le)
        _ = M • (raw m ⊓ raw n) := ((OrderIso.smulRight (β := E) hM).map_inf _ _).symm
        _ = 0 := by rw [hraw_disj, smul_zero]

end InfiniteDimensionalDisjointSeq

end BanachLattice

end
