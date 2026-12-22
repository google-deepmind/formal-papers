module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Higher-Order Jets, Covelocity Spaces, and Higher-Order Tangent Spaces

Reusable Layer 3 theory of $r$-th order contact of curves, $r$-jets $J_x^r(M, N)$, the
$(1, r)$-covelocity space $T_x^{r*} M := J_x^r(M, \mathbb{R})_0$, the $r$-th order tangent space
$T_x^{(r)} M := (T_x^{r*} M)^*$, and the $r$-th order derivative functor $D_x^{(r)} \phi$ on smooth
real manifolds. First-order naturality $T_x^{(1)} M \simeq_{\mathbb{R}} T_x M$, coordinate Taylor
equivalences, exact rank formulas, local chart frames, matrix continuity, and transition maps are
developed in `PaperLib.Geometry.Manifold.JetBundle.HigherOrderFrame`; the explicit $r = 2$ chain
rule on the plane and concrete witnesses live in
`PaperLib.Geometry.Manifold.JetBundle.ChainRule`.

## Main declarations

- `Manifold.MultiIndex`, `Manifold.MultiIndex.order`, `Manifold.card_multiIndex_eq_sum`,
  `Manifold.card_multiIndex_eq_choose`.
- `Manifold.HasCurveContact`, `Manifold.hasCurveContact_equivalence`,
  `Manifold.hasCurveContact_real_iff`.
- `Manifold.HasSameJetAt`, `Manifold.hasSameJetAt_equivalence`, `Manifold.hasSameJetAtSetoid`,
  `Manifold.JetAt`, `Manifold.jetAt`, `Manifold.jetAtTarget`, `Manifold.HasSameJetAt.comp`,
  `Manifold.hasSameJetAt_iff_extend`, `Manifold.hasSameJetAt_iff_chart`,
  `Manifold.hasSameJetAt_iff_extChartAt`.
- `Manifold.CovelocitySpace`, `Manifold.covelocityMk`, `Manifold.covelocityPullback`,
  `Manifold.covelocityPullback_id`, `Manifold.covelocityPullback_comp`.
- `Manifold.HigherTangentSpace`, `Manifold.higherDerivAt`, `Manifold.higherDerivAt_id`,
  `Manifold.higherDerivAt_comp`, `Manifold.higherDerivEquivAt`,
  `Manifold.higherDerivEquivAt_symm_apply`.

## References

* Jintao Deng, Geng Tian, *Higher-order derivatives and their applications to diffeomorphism
  groups*, arXiv:2610.40062 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Multi-indices and their cardinality -/

section MultiIndex

/-- Multi-indices `α : Fin n → ℕ` of total order `1 ≤ ∑ i, α i ≤ r`. -/
abbrev MultiIndex (n r : ℕ) : Type :=
  { α : Fin n → ℕ // 1 ≤ ∑ i, α i ∧ ∑ i, α i ≤ r }

namespace MultiIndex

instance instCoeFun (n r : ℕ) : CoeFun (MultiIndex n r) (fun _ ↦ Fin n → ℕ) :=
  ⟨Subtype.val⟩

@[simp]
theorem coe_mk {n r : ℕ} (α : Fin n → ℕ) (h : 1 ≤ ∑ i, α i ∧ ∑ i, α i ≤ r) :
    ((⟨α, h⟩ : MultiIndex n r) : Fin n → ℕ) = α := rfl

@[ext]
theorem ext {n r : ℕ} {α β : MultiIndex n r} (h : ∀ i, α i = β i) : α = β :=
  Subtype.ext (funext h)

theorem one_le_sum {n r : ℕ} (α : MultiIndex n r) : 1 ≤ ∑ i, α i := α.property.1

theorem sum_le {n r : ℕ} (α : MultiIndex n r) : ∑ i, α i ≤ r := α.property.2

/-- The total order `∑ i, α i` of a multi-index `α`. -/
@[expose]
def order {n r : ℕ} (α : MultiIndex n r) : ℕ :=
  ∑ i, α i

theorem order_def {n r : ℕ} (α : MultiIndex n r) : α.order = ∑ i, α i := rfl

theorem one_le_order {n r : ℕ} (α : MultiIndex n r) : 1 ≤ α.order := α.one_le_sum

theorem order_le {n r : ℕ} (α : MultiIndex n r) : α.order ≤ r := α.sum_le

private def toFinFun {n r : ℕ} (α : MultiIndex n r) : Fin n → Fin (r + 1) := fun i ↦
  ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans α.sum_le)⟩

instance instFintype (n r : ℕ) : Fintype (MultiIndex n r) :=
  let e : MultiIndex n r ≃ { f : Fin n → Fin (r + 1) // 1 ≤ ∑ i, (f i).val ∧ ∑ i, (f i).val ≤ r } :=
    { toFun := fun α ↦ ⟨fun i ↦
        ⟨α i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans α.sum_le)⟩,
        α.one_le_sum, α.sum_le⟩
      invFun := fun f ↦ ⟨fun i ↦ (f.val i).val, ⟨f.property.1, f.property.2⟩⟩
      left_inv := fun α ↦ by ext i; rfl
      right_inv := fun f ↦ by ext i; rfl }
  Fintype.ofEquiv _ e.symm

/-- Bijection between `α : Fin n → ℕ` summing to `k` and multisets `Sym (Fin n) k`. -/
private def symOfSumEquiv (n k : ℕ) :
    { α : Fin n → ℕ // ∑ i, α i = k } ≃ Sym (Fin n) k where
  toFun α :=
    ⟨∑ i : Fin n, Multiset.replicate (α.val i) i, by
      simp only [Multiset.card_sum, Multiset.card_replicate, α.property]⟩
  invFun s :=
    ⟨fun i ↦ s.val.count i, by simp⟩
  left_inv α := by
    ext i
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  right_inv s := by
    ext1
    refine Multiset.ext.mpr fun i ↦ ?_
    change Multiset.count i (∑ x : Fin n, Multiset.replicate (Multiset.count x ↑s) x) = _
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

/-- Partitioning `MultiIndex n r` by total order `k ∈ Finset.Icc 1 r`. -/
private def multiIndexSigmaEquiv (n r : ℕ) :
    MultiIndex n r ≃
      Σ k : Finset.Icc 1 r, { f : Fin n → Fin (r + 1) // ∑ i, (f i).val = k.val } where
  toFun α :=
    ⟨⟨α.order, Finset.mem_Icc.mpr ⟨α.one_le_sum, α.sum_le⟩⟩, ⟨toFinFun α, α.order_def⟩⟩
  invFun p :=
    ⟨fun i ↦ (p.2.val i).val, ⟨by rw [p.2.property]; exact (Finset.mem_Icc.mp p.1.property).1,
      by rw [p.2.property]; exact (Finset.mem_Icc.mp p.1.property).2⟩⟩
  left_inv α := by ext i; rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨f, hf⟩⟩
    change ∑ i, (f i).val = k at hf
    subst hf
    rfl

/-- Restricting bounded exponent tuples summing to `k ≤ r` to unbounded tuples summing to `k`. -/
private def boundedSumEquiv (n r k : ℕ) (hk : k ≤ r) :
    { f : Fin n → Fin (r + 1) // ∑ i, (f i).val = k } ≃ { α : Fin n → ℕ // ∑ i, α i = k } where
  toFun f := ⟨fun i ↦ (f.val i).val, f.property⟩
  invFun α :=
    ⟨fun i ↦ ⟨α.val i, Nat.lt_succ_of_le
      (((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        α.property.le).trans hk)⟩, α.property⟩
  left_inv f := by ext i; rfl
  right_inv α := by ext i; rfl

end MultiIndex

/-- The number of multi-indices in `n` variables of total order `1 ≤ |α| ≤ r` equals
`∑ k ∈ Finset.Icc 1 r, Nat.choose (n + k - 1) k`. -/
theorem card_multiIndex_eq_sum (n r : ℕ) :
    Fintype.card (MultiIndex n r) = ∑ k ∈ Finset.Icc 1 r, Nat.choose (n + k - 1) k := by
  classical
  rw [Fintype.card_congr (MultiIndex.multiIndexSigmaEquiv n r), Fintype.card_sigma,
    Finset.sum_coe_sort (Finset.Icc 1 r)
      (fun k ↦ Fintype.card { f : Fin n → Fin (r + 1) // ∑ i, (f i).val = k })]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ r := (Finset.mem_Icc.mp hk).2
  rw [Fintype.card_congr
    ((MultiIndex.boundedSumEquiv n r k hle).trans (MultiIndex.symOfSumEquiv n k)),
    Sym.card_sym_eq_choose, Fintype.card_fin]

/-- The number of multi-indices in `n` variables of total order `1 ≤ |α| ≤ r` equals
`Nat.choose (n + r) r - 1`. -/
theorem card_multiIndex_eq_choose (n r : ℕ) :
    Fintype.card (MultiIndex n r) = Nat.choose (n + r) r - 1 := by
  rw [card_multiIndex_eq_sum]
  have hsum : ∑ k ∈ Finset.range (r + 1), Nat.choose (n + k - 1) k = Nat.choose (n + r) r := by
    have h := Nat.sum_range_multichoose r n
    simp only [Nat.multichoose_eq] at h
    rw [h, add_comm r n, Nat.choose_symm_add]
  rcases r with _ | r
  · simp
  · rw [Finset.sum_range_succ'] at hsum
    have hIcc : Finset.Icc 1 (r + 1) = (Finset.range (r + 1)).map (addLeftEmbedding 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_map]
    simp only [addLeftEmbedding_apply, Nat.choose_zero_right] at hsum ⊢
    have hsub := congrArg (· - 1) hsum
    simp only [add_comm 1, Nat.add_sub_cancel] at hsub ⊢
    exact hsub

end MultiIndex

/-! ### Calculus helpers for curve contact and jets -/

section CalculusHelpers

private theorem iteratedDeriv_sub_apply_of_contDiffAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : 𝕜 → F} {t : 𝕜} {k : ℕ} (hf : ContDiffAt 𝕜 k f t) (hg : ContDiffAt 𝕜 k g t) :
    iteratedDeriv k (f - g) t = iteratedDeriv k f t - iteratedDeriv k g t := by
  simp only [iteratedDeriv, iteratedFDeriv_sub_apply hf hg, sub_apply]

private theorem iteratedDeriv_comp_eq_sum_orderedFinpartition {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → F} {γ : ℝ → E} {t : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g (γ t)) (hγ : ContDiffAt ℝ k γ t) :
    iteratedDeriv k (g ∘ γ) t =
      ∑ c : OrderedFinpartition k, iteratedFDeriv ℝ c.length g (γ t) fun j ↦
        iteratedDeriv (c.partSize j) γ t :=
  iteratedDeriv_vcomp_eq_sum_orderedFinpartition hg hγ le_rfl

private theorem iteratedDeriv_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x₀ v : E} {k : ℕ}
    (hg : ContDiffAt ℝ k g x₀) :
    iteratedDeriv k (fun t : ℝ ↦ g (x₀ + t • v)) 0 =
      iteratedFDeriv ℝ k g x₀ (fun _ ↦ v) := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hcomp : (fun t : ℝ ↦ g (x₀ + t • v)) = (fun u ↦ g (x₀ + u)) ∘ L := by
    ext t; simp [L]
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := k) le_rfl (by simp)
  let s : Set E := (fun u : E ↦ x₀ + u) ⁻¹' U
  have hs_nhds : s ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  have h0s : (0 : E) ∈ interior s := mem_interior_iff_mem_nhds.mpr hs_nhds
  have hgs : ContDiffOn ℝ k (fun u ↦ g (x₀ + u)) (interior s) := by
    intro u hu
    have hu' : u ∈ s := interior_subset hu
    exact (hgU (x₀ + u) hu').comp u
      (contDiffAt_const.add contDiffAt_id).contDiffWithinAt
      (fun y hy ↦ (interior_subset hy : y ∈ s))
  have hLs_open : IsOpen (L ⁻¹' interior s) := isOpen_interior.preimage L.continuous
  have h0Ls : (0 : ℝ) ∈ L ⁻¹' interior s := by simpa [L] using h0s
  rw [hcomp, iteratedDeriv, ← iteratedFDerivWithin_univ,
    ← iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr (hLs_open.mem_nhds h0Ls)),
    L.iteratedFDerivWithin_comp_right hgs isOpen_interior.uniqueDiffOn hLs_open.uniqueDiffOn
      (by simpa [L] using h0s) le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    iteratedFDerivWithin_of_isOpen k isOpen_interior h0s, L, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul]
  rw [iteratedFDeriv_comp_add_left k x₀ 0, add_zero]

/-- For a symmetric `k`-multilinear map `M : E [×k]→L[ℝ] F` that vanishes on the diagonal
`M (fun _ ↦ w) = 0`, we have `M = 0` (polarization identity). -/
private theorem continuousMultilinearMap_eq_zero_of_diag_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (M : E [×k]→L[ℝ] F)
    (hsymm : ∀ (v : Fin k → E) (σ : Equiv.Perm (Fin k)), M (v ∘ σ) = M v)
    (hdiag : ∀ w : E, M (fun _ ↦ w) = 0) :
    M = 0 := by
  ext v
  let diagL : E →L[ℝ] (Fin k → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
  let Q : E → F := fun w ↦ M (diagL w)
  have hQ0 : Q = 0 := funext hdiag
  have hQ_iter : iteratedFDeriv ℝ k Q 0 v = (Nat.factorial k : ℝ) • M v := by
    have hM_iter : iteratedFDeriv ℝ k (M : (Fin k → E) → F) 0 = M.iteratedFDeriv k 0 :=
      congrFun (M.iteratedFDeriv_eq k) 0
    have hQ_comp : Q = (M : (Fin k → E) → F) ∘ diagL := rfl
    rw [hQ_comp, diagL.iteratedFDeriv_comp_right M.contDiff 0 le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hM_iter]
    simp only [ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
      ContinuousMultilinearMap.iteratedFDerivComponent_apply]
    trans ∑ _e : Fin k ↪ Fin k, M v
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective e (e.injective.bijective_of_finite)
      have hrange : ∀ i : Fin k, i ∈ Set.range e := fun i ↦ σ.surjective i
      trans M (v ∘ σ.symm)
      · congr 1
        ext i
        rw [dite_eq_left_of_eq_true (eq_true (hrange i))]
        simp only [diagL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply,
          Function.comp_apply]
        congr 1
        apply σ.injective
        rw [σ.apply_symm_apply]
        simp only [σ, Equiv.ofBijective_apply]
        have h1 := congrArg Subtype.val
          ((@Function.Embedding.toEquivRange _ _ _
            (fun _ _ ↦ Classical.propDecidable _) e).apply_symm_apply ⟨i, hrange i⟩)
        simpa only [Function.Embedding.toEquivRange_apply] using h1
      · exact hsymm v σ.symm
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Nat.descFactorial_self, Nat.cast_smul_eq_nsmul ℝ]
  have hQ_zero : iteratedFDeriv ℝ k Q 0 v = 0 := by rw [hQ0]; simp
  rw [hQ_zero] at hQ_iter
  exact (smul_eq_zero.mp hQ_iter.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Symmetry of `iteratedFDeriv ℝ k g x` for a `ContDiffAt ℝ ∞` function on a finite-dimensional
real normed space, proved via bump localization. -/
private theorem iteratedFDeriv_comp_perm_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} (hg : ContDiffAt ℝ ∞ g x) {k : ℕ} (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k g x (v ∘ σ) = iteratedFDeriv ℝ k g x v := by
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := k) (by simp) (by simp)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hU
  let c : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let G : E → F := fun y ↦ c y • g y
  have hG : ContDiff ℝ k G := by
    refine contMDiff_iff_contDiff.mp (contMDiff_of_tsupport fun y hy ↦ ?_)
    have hyc : y ∈ Metric.closedBall x (δ / 2) := by
      have hsub : tsupport G ⊆ Metric.closedBall x (δ / 2) :=
        (tsupport_smul_subset_left c g).trans c.tsupport_eq.le
      exact hsub hy
    have hyB : y ∈ Metric.ball x δ := lt_of_le_of_lt hyc (half_lt_self hδ0)
    have hcont : ContDiffAt ℝ k g y :=
      (hgU.contDiffWithinAt (hδ hyB)).contDiffAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyB) fun _ hz ↦ hδ hz)
    exact ((c.contDiffAt.of_le (by exact_mod_cast le_top)).smul hcont).contMDiffAt
  have hev : g =ᶠ[𝓝 x] G := by
    filter_upwards [c.eventuallyEq_one] with y hy
    simp [G, hy]
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  classical
  have hperm : (List.ofFn (v ∘ σ)).Perm (List.ofFn v) := by
    refine List.perm_iff_count.mpr fun a ↦ ?_
    simp only [List.count_ofFn, Function.comp_apply]
    refine Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by simpa using hi)
      (fun i₁ _ i₂ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hG,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hG,
    hperm.iteratedFDerivAlong_eq (n := k) hG (by rw [List.length_ofFn])]

/-- Polarization identity for `iteratedFDeriv ℝ k g x`: if `g` is `ContDiffAt ℝ ∞` at `x` on a
finite-dimensional real space and `iteratedFDeriv ℝ k g x (fun _ ↦ w) = 0` for all `w : E`, then
`iteratedFDeriv ℝ k g x = 0`. -/
private theorem iteratedFDeriv_eq_zero_of_diag_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} {k : ℕ} (hg : ContDiffAt ℝ ∞ g x)
    (hdiag : ∀ w : E, iteratedFDeriv ℝ k g x (fun _ ↦ w) = 0) :
    iteratedFDeriv ℝ k g x = 0 :=
  continuousMultilinearMap_eq_zero_of_diag_eq_zero (iteratedFDeriv ℝ k g x)
    (iteratedFDeriv_comp_perm_of_contDiffAt hg) hdiag

end CalculusHelpers

/-! ### $r$-th order contact of curves and $r$-jets -/

section ContactAndJets

/-- Two smooth curves `γ₁, γ₂ : ℝ → N` have `r`-th order contact at `0` if for every smooth
real-valued function `f : N → ℝ` and every `k ≤ r`, `iteratedDeriv k (f ∘ γ₁ - f ∘ γ₂) 0 = 0`. -/
def HasCurveContact {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : Type*} [TopologicalSpace G] (IN : ModelWithCorners ℝ F' G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (r : ℕ) (γ₁ γ₂ : ℝ → N) : Prop :=
  ∀ f : N → ℝ, ContMDiff IN 𝓘(ℝ, ℝ) ∞ f →
    ∀ k ≤ r, iteratedDeriv k (f ∘ γ₁ - f ∘ γ₂) 0 = 0

/-- Defining formula for `Manifold.HasCurveContact`. -/
theorem hasCurveContact_def {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : Type*} [TopologicalSpace G] (IN : ModelWithCorners ℝ F' G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (r : ℕ) (γ₁ γ₂ : ℝ → N) :
    HasCurveContact IN r γ₁ γ₂ ↔
      ∀ f : N → ℝ, ContMDiff IN 𝓘(ℝ, ℝ) ∞ f →
        ∀ k ≤ r, iteratedDeriv k (f ∘ γ₁ - f ∘ γ₂) 0 = 0 := Iff.rfl

section
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem hasCurveContact_refl (r : ℕ) (γ : ℝ → N) : HasCurveContact IN r γ γ := by
  intro f _ k _
  simp

theorem hasCurveContact_symm {r : ℕ} {γ₁ γ₂ : ℝ → N} (h : HasCurveContact IN r γ₁ γ₂) :
    HasCurveContact IN r γ₂ γ₁ := by
  intro f hf k hk
  have h0 := h f hf k hk
  have hneg : f ∘ γ₂ - f ∘ γ₁ = -(f ∘ γ₁ - f ∘ γ₂) := by ext t; simp
  rw [hneg, iteratedDeriv_neg, h0, neg_zero]

/-- `HasCurveContact IN r` is transitive on smooth curves `γ₁, γ₂, γ₃ : ℝ → N`. -/
theorem hasCurveContact_trans {r : ℕ} {γ₁ γ₂ γ₃ : ℝ → N}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IN ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IN ∞ γ₂)
    (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) IN ∞ γ₃)
    (h₁₂ : HasCurveContact IN r γ₁ γ₂) (h₂₃ : HasCurveContact IN r γ₂ γ₃) :
    HasCurveContact IN r γ₁ γ₃ := by
  intro f hf k hk
  have hsub : f ∘ γ₁ - f ∘ γ₃ = (f ∘ γ₁ - f ∘ γ₂) + (f ∘ γ₂ - f ∘ γ₃) := by
    ext t; simp [sub_eq_add_neg, add_assoc]
  have h12' : ContDiffAt ℝ k (f ∘ γ₁ - f ∘ γ₂) 0 :=
    (((hf.comp hγ₁).contDiff.of_le (by simp)).sub
      ((hf.comp hγ₂).contDiff.of_le (by simp))).contDiffAt
  have h23' : ContDiffAt ℝ k (f ∘ γ₂ - f ∘ γ₃) 0 :=
    (((hf.comp hγ₂).contDiff.of_le (by simp)).sub
      ((hf.comp hγ₃).contDiff.of_le (by simp))).contDiffAt
  rw [hsub, iteratedDeriv_add h12' h23', h₁₂ f hf k hk, h₂₃ f hf k hk, add_zero]

/-- `HasCurveContact IN r` is an equivalence relation on smooth curves `C^∞⟮𝓘(ℝ, ℝ), ℝ; IN, N⟯`. -/
theorem hasCurveContact_equivalence (IN : ModelWithCorners ℝ F' G) (r : ℕ) :
    Equivalence (fun γ₁ γ₂ : C^∞⟮𝓘(ℝ, ℝ), ℝ; IN, N⟯ ↦ HasCurveContact IN r γ₁ γ₂) where
  refl γ := hasCurveContact_refl r γ
  symm h := hasCurveContact_symm h
  trans {γ₁ γ₂ γ₃} h₁₂ h₂₃ :=
    hasCurveContact_trans γ₁.contMDiff γ₂.contMDiff γ₃.contMDiff h₁₂ h₂₃

/-- Two smooth curves `γ₁, γ₂ : ℝ → ℝ` have `r`-th order contact at `0` if and only if all of their
derivatives of order `k ≤ r` at `0` coincide. -/
theorem hasCurveContact_real_iff {r : ℕ} {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ₂) :
    HasCurveContact 𝓘(ℝ, ℝ) r γ₁ γ₂ ↔
      ∀ k ≤ r, iteratedDeriv k γ₁ 0 = iteratedDeriv k γ₂ 0 := by
  refine ⟨fun h k hk ↦ ?_, fun h f hf k hk ↦ ?_⟩
  · have hid : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) := contMDiff_id
    have h0 := h id hid k hk
    have h1' : ContDiffAt ℝ k γ₁ 0 := (hγ₁.contDiff.of_le (by simp)).contDiffAt
    have h2' : ContDiffAt ℝ k γ₂ 0 := (hγ₂.contDiff.of_le (by simp)).contDiffAt
    simpa [iteratedDeriv_sub_apply_of_contDiffAt h1' h2', sub_eq_zero] using h0
  · have hf' : ContDiff ℝ ∞ f := hf.contDiff
    have hγ₁' : ContDiffAt ℝ ∞ γ₁ 0 := hγ₁.contDiff.contDiffAt
    have hγ₂' : ContDiffAt ℝ ∞ γ₂ 0 := hγ₂.contDiff.contDiffAt
    have h1' : ContDiffAt ℝ k (f ∘ γ₁) 0 := (hf'.contDiffAt.comp 0 hγ₁').of_le (by simp)
    have h2' : ContDiffAt ℝ k (f ∘ γ₂) 0 := (hf'.contDiffAt.comp 0 hγ₂').of_le (by simp)
    rw [iteratedDeriv_sub_apply_of_contDiffAt h1' h2', sub_eq_zero,
      iteratedDeriv_comp_eq_sum_orderedFinpartition (hf'.contDiffAt.of_le (by simp))
        (hγ₁'.of_le (by simp)),
      iteratedDeriv_comp_eq_sum_orderedFinpartition (hf'.contDiffAt.of_le (by simp))
        (hγ₂'.of_le (by simp))]
    have hval : γ₁ 0 = γ₂ 0 := by simpa using h 0 (Nat.zero_le r)
    rw [hval]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    ext j
    exact h (c.partSize j) ((c.partSize_le j).trans hk)

end

/-! ### Localization on manifold charts via `SmoothBumpFunction` -/

section BumpLocalization

/-- On a Hausdorff finite-dimensional boundaryless manifold, a continuous linear functional `L`
composed with a maximal-atlas chart `e'` around `y ∈ e'.source` extends locally to a globally
smooth function `f : N → ℝ`. -/
private theorem exists_contMDiff_eventuallyEq_comp_extend
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F' G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    {y : N} {e' : OpenPartialHomeomorph N G} (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    (hy : y ∈ e'.source) (L : F' →L[ℝ] ℝ) :
    ∃ f : N → ℝ, ContMDiff IN 𝓘(ℝ, ℝ) ∞ f ∧
      f =ᶠ[𝓝 y] (fun z ↦ L (e'.extend IN z)) := by
  have hU : e'.source ∈ 𝓝 y := e'.open_source.mem_nhds hy
  obtain ⟨b, hb_sub, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := IN) hU).mem_iff.mp hU
  let f : N → ℝ := fun z ↦ b z • L (e'.extend IN z)
  refine ⟨f, contMDiff_of_tsupport fun z hz ↦ ?_, ?_⟩
  · have hzb : z ∈ tsupport (b : N → ℝ) := tsupport_smul_subset_left (b : N → ℝ) _ hz
    have hze' : z ∈ e'.source := hb_sub hzb
    have hf_loc : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ (fun w ↦ L (e'.extend IN w)) z :=
      L.contMDiffAt.comp z (e'.contMDiffAt_extend he' hze')
    exact (b.contMDiffAt.smul hf_loc : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ f z)
  · filter_upwards [b.eventuallyEq_one] with z hz
    simp [f, hz]

/-- On a Hausdorff finite-dimensional manifold, any two distinct points are separated by a smooth
real-valued function. -/
private theorem exists_contMDiff_ne_of_ne
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F' G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    {p q : N} (hpq : p ≠ q) :
    ∃ f : N → ℝ, ContMDiff IN 𝓘(ℝ, ℝ) ∞ f ∧ f p ≠ f q := by
  have hU : ({q}ᶜ : Set N) ∈ 𝓝 p := isOpen_compl_singleton.mem_nhds (by simpa using hpq)
  obtain ⟨b, hb_sub, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := IN) hU).mem_iff.mp hU
  refine ⟨b, b.contMDiff, ?_⟩
  rw [b.eq_one]
  have hqb : q ∉ support b := fun h ↦ (hb_sub (subset_tsupport b h)) rfl
  rw [Function.notMem_support.mp hqb]
  exact one_ne_zero

/-- Extending a smooth curve germ near `0` inside a chart target on a boundaryless
finite-dimensional space to a global smooth curve `ℝ → M` starting at `x`. -/
private theorem exists_smooth_curve_eventuallyEq_extend_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : M} {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (hx : x ∈ e.source) (w : E) :
    ∃ h : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) IM ∞ h ∧ h 0 = x ∧
      (e.extend IM ∘ h) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ e.extend IM x + t • w) := by
  let line : ℝ → E := fun t ↦ e.extend IM x + t • w
  have hline_cont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have h_open : IsOpen (e.extend IM).target := e.isOpen_extend_target
  have h0_mem : e.extend IM x ∈ (e.extend IM).target :=
    (e.extend IM).map_source (by rwa [e.extend_source])
  have hline0 : line 0 = e.extend IM x := by simp [line]
  have hU : line ⁻¹' (e.extend IM).target ∈ 𝓝 (0 : ℝ) :=
    hline_cont.continuousAt.preimage_mem_nhds (h_open.mem_nhds (hline0 ▸ h0_mem))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hU
  let c : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let γ : ℝ → E := fun t ↦ e.extend IM x + (c t * t) • w
  have hγ_mem : ∀ t : ℝ, γ t ∈ (e.extend IM).target := by
    intro t
    by_cases ht : |t| < δ / 2
    · have hct : c t * t ∈ Metric.ball (0 : ℝ) δ := by
        have hc_le : |c t| ≤ 1 := abs_le.mpr ⟨by linarith [c.nonneg (x := t)], c.le_one⟩
        have hmul : |c t * t| ≤ 1 * (δ / 2) := by
          rw [abs_mul]
          exact mul_le_mul hc_le ht.le (abs_nonneg t) zero_le_one
        have hlt : dist (c t * t) 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          linarith
        exact hlt
      exact hδ hct
    · have hc0 : c t = 0 := by
        apply c.zero_of_le_dist
        rw [Real.dist_eq, sub_zero]
        exact le_of_not_gt ht
      simpa [γ, hc0] using h0_mem
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    contDiff_const.add ((c.contDiff.mul contDiff_id).smul contDiff_const)
  let h : ℝ → M := fun t ↦ (e.extend IM).symm (γ t)
  have hh_smooth : ContMDiff 𝓘(ℝ, ℝ) IM ∞ h := by
    intro t
    have hsymm : ContMDiffAt 𝓘(ℝ, E) IM ∞ (e.extend IM).symm (γ t) := by
      have hsrc : (e.extend IM).target = IM '' e.target := e.extend_target'
      have hon : ContMDiffOn 𝓘(ℝ, E) IM ∞ (e.extend IM).symm (IM '' e.target) :=
        contMDiffOn_extend_symm he
      exact hon.contMDiffAt (by rw [← hsrc]; exact h_open.mem_nhds (hγ_mem t))
    exact hsymm.comp t hγ_smooth.contMDiff.contMDiffAt
  refine ⟨h, hh_smooth, ?_, ?_⟩
  · simp only [h, γ, zero_smul, add_zero, mul_zero]
    exact e.extend_left_inv hx
  · filter_upwards [c.eventuallyEq_one] with t ht
    have ht1 : c t = 1 := ht
    have hγeq : γ t = e.extend IM x + t • w := by simp [γ, ht1]
    rw [Function.comp_apply]
    change (e.extend IM) ((e.extend IM).symm (γ t)) = _
    rw [(e.extend IM).right_inv (hγ_mem t), hγeq]

end BumpLocalization

/-! ### $r$-jets of smooth maps and chart characterization -/

section RJets

/-- Two smooth maps `φ, ψ : M → N` have the same `r`-jet at `x ∈ M` if for every smooth curve
`h : ℝ → M` with `h 0 = x`, the image curves `φ ∘ h` and `ψ ∘ h` have `r`-th order contact at
`0`. -/
def HasSameJetAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : Type*} [TopologicalSpace G] (IN : ModelWithCorners ℝ F' G)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (r : ℕ) (x : M) (φ ψ : M → N) : Prop :=
  ∀ h : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) IM ∞ h → h 0 = x → HasCurveContact IN r (φ ∘ h) (ψ ∘ h)

/-- Defining formula for `Manifold.HasSameJetAt`. -/
theorem hasSameJetAt_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : Type*} [TopologicalSpace G] (IN : ModelWithCorners ℝ F' G)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (r : ℕ) (x : M) (φ ψ : M → N) :
    HasSameJetAt IM IN r x φ ψ ↔
      ∀ h : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) IM ∞ h → h 0 = x →
        HasCurveContact IN r (φ ∘ h) (ψ ∘ h) := Iff.rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem hasSameJetAt_refl (r : ℕ) (x : M) (φ : M → N) : HasSameJetAt IM IN r x φ φ :=
  fun _ _ _ ↦ hasCurveContact_refl r _

theorem hasSameJetAt_symm {r : ℕ} {x : M} {φ ψ : M → N} (h : HasSameJetAt IM IN r x φ ψ) :
    HasSameJetAt IM IN r x ψ φ :=
  fun γ hγ h0 ↦ hasCurveContact_symm (h γ hγ h0)

/-- `HasSameJetAt` is transitive on smooth maps `φ₁, φ₂, φ₃ : M → N`. -/
theorem hasSameJetAt_trans {r : ℕ} {x : M} {φ₁ φ₂ φ₃ : M → N}
    (hφ₁ : ContMDiff IM IN ∞ φ₁) (hφ₂ : ContMDiff IM IN ∞ φ₂) (hφ₃ : ContMDiff IM IN ∞ φ₃)
    (h₁₂ : HasSameJetAt IM IN r x φ₁ φ₂) (h₂₃ : HasSameJetAt IM IN r x φ₂ φ₃) :
    HasSameJetAt IM IN r x φ₁ φ₃ :=
  fun γ hγ h0 ↦ hasCurveContact_trans (hφ₁.comp hγ) (hφ₂.comp hγ) (hφ₃.comp hγ)
    (h₁₂ γ hγ h0) (h₂₃ γ hγ h0)

/-- `HasSameJetAt` is an equivalence relation on `ContMDiffMap IM IN ∞`. -/
theorem hasSameJetAt_equivalence (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F' G)
    (r : ℕ) (x : M) :
    Equivalence (fun φ ψ : C^∞⟮IM, M; IN, N⟯ ↦ HasSameJetAt IM IN r x φ ψ) where
  refl φ := hasSameJetAt_refl r x φ
  symm h := hasSameJetAt_symm h
  trans {φ₁ φ₂ φ₃} h₁₂ h₂₃ :=
    hasSameJetAt_trans φ₁.contMDiff φ₂.contMDiff φ₃.contMDiff h₁₂ h₂₃

/-- The `Setoid` of having the same `r`-jet at `x ∈ M` on `C^∞⟮IM, M; IN, N⟯`. -/
@[expose]
def hasSameJetAtSetoid (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F' G)
    (r : ℕ) (x : M) :
    Setoid C^∞⟮IM, M; IN, N⟯ where
  r φ ψ := HasSameJetAt IM IN r x φ ψ
  iseqv := hasSameJetAt_equivalence IM IN r x

/-- The space `J_x^r(M, N)` of `r`-jets at `x ∈ M` of smooth maps `M → N`. -/
@[expose]
def JetAt (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F' G)
    (r : ℕ) (x : M) : Type _ :=
  Quotient (hasSameJetAtSetoid IM IN (M := M) (N := N) r x)

/-- The `r`-jet `j_x^r φ ∈ J_x^r(M, N)` of a smooth map `φ : C^∞⟮IM, M; IN, N⟯` at `x ∈ M`. -/
@[expose]
def jetAt (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F' G)
    (r : ℕ) (x : M) (φ : C^∞⟮IM, M; IN, N⟯) : JetAt IM IN (M := M) (N := N) r x :=
  Quotient.mk (hasSameJetAtSetoid IM IN r x) φ

@[simp]
theorem jetAt_eq_iff {r : ℕ} {x : M} {φ ψ : C^∞⟮IM, M; IN, N⟯} :
    jetAt IM IN r x φ = jetAt IM IN r x ψ ↔ HasSameJetAt IM IN r x φ ψ :=
  Quotient.eq

/-- If two smooth maps have the same `r`-jet at `x` (with `[T2Space N]` and
`[FiniteDimensional ℝ F']`), then they agree at `x`: `φ x = ψ x`. -/
theorem eq_at_of_hasSameJetAt [FiniteDimensional ℝ F'] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} {x : M} {φ ψ : M → N} (h : HasSameJetAt IM IN r x φ ψ) : φ x = ψ x := by
  by_contra hne
  obtain ⟨f, hf, hfne⟩ := exists_contMDiff_ne_of_ne (IN := IN) hne
  have hconst : ContMDiff 𝓘(ℝ, ℝ) IM ∞ (fun _ : ℝ ↦ x) := contMDiff_const
  have h0 := h (fun _ ↦ x) hconst rfl f hf 0 (Nat.zero_le r)
  simp only [iteratedDeriv_zero, Pi.sub_apply, Function.comp_apply, sub_eq_zero] at h0
  exact hfne h0

/-- The target point `φ x ∈ N` of an `r`-jet `j_x^r φ ∈ J_x^r(M, N)`. -/
@[expose]
def jetAtTarget [FiniteDimensional ℝ F'] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} {x : M} : JetAt IM IN (M := M) (N := N) r x → N :=
  Quotient.lift (fun φ : C^∞⟮IM, M; IN, N⟯ ↦ φ x)
    fun _ _ h ↦ eq_at_of_hasSameJetAt h

@[simp]
theorem jetAtTarget_jetAt [FiniteDimensional ℝ F'] [IsManifold IN ∞ N] [T2Space N]
    (r : ℕ) (x : M) (φ : C^∞⟮IM, M; IN, N⟯) :
    jetAtTarget (jetAt IM IN r x φ) = φ x := rfl

end

section JetComposition

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

/-- `HasCurveContact` is preserved by post-composition with any smooth map `φ : M₂ → M₃`. -/
theorem HasCurveContact.comp {r : ℕ} {γ₁ γ₂ : ℝ → M₂}
    (hγ : HasCurveContact I₂ r γ₁ γ₂) {φ : M₂ → M₃} (hφ : ContMDiff I₂ I₃ ∞ φ) :
    HasCurveContact I₃ r (φ ∘ γ₁) (φ ∘ γ₂) := by
  intro f hf k hk
  simpa [Function.comp_assoc] using hγ (f ∘ φ) (hf.comp hφ) k hk

/-- `HasSameJetAt` is preserved under composition: if `φ₁, φ₂` have the same `r`-jet at `x` and
`ψ₁, ψ₂` have the same `r`-jet at `φ₁ x`, then `ψ₁ ∘ φ₁` and `ψ₂ ∘ φ₂` have the same `r`-jet at
`x`. -/
theorem HasSameJetAt.comp
    {r : ℕ} {x : M₁} {φ₁ φ₂ : M₁ → M₂} {ψ₁ ψ₂ : M₂ → M₃}
    (hφ₁ : ContMDiff I₁ I₂ ∞ φ₁) (hφ₂ : ContMDiff I₁ I₂ ∞ φ₂)
    (hψ₁ : ContMDiff I₂ I₃ ∞ ψ₁) (hψ₂ : ContMDiff I₂ I₃ ∞ ψ₂)
    (hφ : HasSameJetAt I₁ I₂ r x φ₁ φ₂) (hψ : HasSameJetAt I₂ I₃ r (φ₁ x) ψ₁ ψ₂) :
    HasSameJetAt I₁ I₃ r x (ψ₁ ∘ φ₁) (ψ₂ ∘ φ₂) := by
  intro γ hγ h0
  have h1 : HasCurveContact I₃ r (ψ₁ ∘ (φ₁ ∘ γ)) (ψ₂ ∘ (φ₁ ∘ γ)) :=
    hψ (φ₁ ∘ γ) (hφ₁.comp hγ) (by simp [h0])
  have h2 : HasCurveContact I₃ r (ψ₂ ∘ (φ₁ ∘ γ)) (ψ₂ ∘ (φ₂ ∘ γ)) :=
    (hφ γ hγ h0).comp hψ₂
  exact hasCurveContact_trans (hψ₁.comp (hφ₁.comp hγ)) (hψ₂.comp (hφ₁.comp hγ))
    (hψ₂.comp (hφ₂.comp hγ)) h1 h2

end JetComposition

/-- Local `ContDiffAt` regularity of `f ∘ (e.extend I).symm` at `e.extend I y` for `y ∈ e.source`
on a boundaryless manifold. -/
theorem contDiffAt_comp_extend_symm
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    {y : M} (hy : y ∈ e.source) {f : M → F} (hf : ContMDiffAt I 𝓘(ℝ, F) n f y) :
    ContDiffAt ℝ n (f ∘ (e.extend I).symm) (e.extend I y) := by
  have hmem : e.extend I y ∈ (e.extend I).target :=
    (e.extend I).map_source (by rwa [e.extend_source])
  have hopen : IsOpen (e.extend I).target := e.isOpen_extend_target
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I n (e.extend I).symm (e.extend I y) := by
    have hon : ContMDiffOn 𝓘(ℝ, E) I n (e.extend I).symm (e.extend I).target := by
      rw [e.extend_target']
      exact contMDiffOn_extend_symm he
    exact hon.contMDiffAt (hopen.mem_nhds hmem)
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (f ∘ (e.extend I).symm) (e.extend I y) :=
    ContMDiffAt.comp (e.extend I y)
      (by rwa [e.extend_left_inv hy]) hsymm
  exact contMDiffAt_iff_contDiffAt.mp hcomp

/-- Local `ContDiffAt` regularity of `e'.extend IN ∘ f ∘ (e.extend IM).symm` at `e.extend IM x`
when `x ∈ e.source` and `f x ∈ e'.source` on boundaryless manifolds. -/
theorem contDiffAt_writtenInExtend
    {E H M F' G N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [IM.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace G]
    {IN : ModelWithCorners ℝ F' G} [TopologicalSpace N] [ChartedSpace G N]
    {n : WithTop ℕ∞} {f : M → N} {x : M} (hf : ContMDiffAt IM IN n f x)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM n M) (hx : x ∈ e.source)
    {e' : OpenPartialHomeomorph N G} (he' : e' ∈ IsManifold.maximalAtlas IN n N)
    (hfx : f x ∈ e'.source) :
    ContDiffAt ℝ n (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x) := by
  have he_symm : ContMDiffAt 𝓘(ℝ, E) IM n (e.extend IM).symm (e.extend IM x) := by
    have hmem : e.extend IM x ∈ (e.extend IM).target :=
      (e.extend IM).map_source (by rwa [e.extend_source])
    have hon : ContMDiffOn 𝓘(ℝ, E) IM n (e.extend IM).symm (e.extend IM).target := by
      rw [e.extend_target']
      exact contMDiffOn_extend_symm he
    exact hon.contMDiffAt (e.isOpen_extend_target.mem_nhds hmem)
  have he'_ext : ContMDiffAt IN 𝓘(ℝ, F') n (e'.extend IN) (f x) :=
    e'.contMDiffAt_extend he' hfx
  have h1 : ContMDiffAt 𝓘(ℝ, E) IN n (f ∘ (e.extend IM).symm) (e.extend IM x) :=
    ContMDiffAt.comp (e.extend IM x) (by rwa [e.extend_left_inv hx]) he_symm
  have he'_ext' :
      ContMDiffAt IN 𝓘(ℝ, F') n (e'.extend IN) ((f ∘ (e.extend IM).symm) (e.extend IM x)) := by
    simpa only [Function.comp_apply, e.extend_left_inv hx] using he'_ext
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F') n (e'.extend IN ∘ f ∘ (e.extend IM).symm)
      (e.extend IM x) :=
    ContMDiffAt.comp (e.extend IM x) he'_ext' h1
  exact contMDiffAt_iff_contDiffAt.mp h2

/-- Commuting `iteratedDeriv` with a continuous linear functional `L : F' →L[ℝ] ℝ`. -/
private theorem iteratedDeriv_comp_continuousLinearMap
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (L : F' →L[ℝ] ℝ) {g : ℝ → F'} {t : ℝ} {k : ℕ} (hg : ContDiffAt ℝ k g t) :
    iteratedDeriv k (L ∘ g) t = L (iteratedDeriv k g t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have h_ev : iteratedDeriv k (L ∘ g) =ᶠ[𝓝 t] L ∘ iteratedDeriv k g := by
      obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := k + 1) le_rfl (by simp)
      filter_upwards [interior_mem_nhds.mpr hU] with s hs
      have hgs : ContDiffAt ℝ k g s :=
        ((hgU s (interior_subset hs)).contDiffAt
          (mem_interior_iff_mem_nhds.mp hs)).of_le (by exact_mod_cast Nat.le_succ k)
      exact ih hgs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, h_ev.deriv_eq, Function.comp_def]
    have hd : DifferentiableAt ℝ (iteratedDeriv k g) t := by
      have hk : ((1 : ℕ) : ℕ∞ω) + (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by
        exact_mod_cast (by omega : 1 + k ≤ k + 1)
      have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k g) t := hg.iteratedFDeriv_right hk
      have h2 : ContDiffAt ℝ 1 (iteratedDeriv k g) t := by
        change ContDiffAt ℝ 1 (fun s ↦ (iteratedFDeriv ℝ k g s) (fun _ ↦ (1 : ℝ))) t
        exact (ContinuousLinearMap.contDiff (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin k ↦ ℝ) F' (fun _ ↦ (1 : ℝ)))).contDiffAt.comp t h1
      exact h2.differentiableAt one_ne_zero
    exact (L.hasFDerivAt.comp t hd.hasFDerivAt).hasDerivAt.deriv

section JetChartCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F' G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

/-- Chart characterization of `HasCurveContact`: two smooth curves `γ₁, γ₂ : ℝ → N` have `r`-th
order contact at `0` if and only if `γ₁ 0 = γ₂ 0` and for a maximal-atlas chart `e'` at `γ₁ 0`,
all derivatives of `e'.extend IN ∘ γ₁` and `e'.extend IN ∘ γ₂` of order `k ≤ r` coincide at
`0`. -/
theorem hasCurveContact_iff_extend
    {r : ℕ} {γ₁ γ₂ : ℝ → N} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IN ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IN ∞ γ₂)
    {e' : OpenPartialHomeomorph N G} (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    (h1 : γ₁ 0 ∈ e'.source) :
    HasCurveContact IN r γ₁ γ₂ ↔
      γ₁ 0 = γ₂ 0 ∧
        ∀ k ≤ r, iteratedDeriv k (e'.extend IN ∘ γ₁) 0 =
          iteratedDeriv k (e'.extend IN ∘ γ₂) 0 := by
  constructor
  · intro h
    have h0 : γ₁ 0 = γ₂ 0 := by
      by_contra hne
      obtain ⟨f, hf, hfne⟩ := exists_contMDiff_ne_of_ne (IN := IN) hne
      have hk := h f hf 0 (Nat.zero_le r)
      simp only [iteratedDeriv_zero, Pi.sub_apply, Function.comp_apply, sub_eq_zero] at hk
      exact hfne hk
    refine ⟨h0, fun k hk ↦ ?_⟩
    have h2 : γ₂ 0 ∈ e'.source := h0 ▸ h1
    rw [← sub_eq_zero]
    by_contra hne
    have hnorm_ne : ‖iteratedDeriv k (e'.extend IN ∘ γ₁) 0 -
        iteratedDeriv k (e'.extend IN ∘ γ₂) 0‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    obtain ⟨L, hL⟩ := exists_dual_vector ℝ _ hnorm_ne
    obtain ⟨f, hf, hf_ev⟩ :=
      exists_contMDiff_eventuallyEq_comp_extend he' h1 L.toContinuousLinearMap
    have hev1 : f ∘ γ₁ =ᶠ[𝓝 (0 : ℝ)] (L ∘ (e'.extend IN ∘ γ₁)) :=
      hf_ev.comp_tendsto hγ₁.continuous.continuousAt
    have hev2 : f ∘ γ₂ =ᶠ[𝓝 (0 : ℝ)] (L ∘ (e'.extend IN ∘ γ₂)) :=
      hf_ev.comp_tendsto (h0 ▸ hγ₂.continuous.continuousAt)
    have hγ1_cd : ContDiffAt ℝ k (e'.extend IN ∘ γ₁) 0 :=
      (contMDiffAt_iff_contDiffAt.mp ((e'.contMDiffAt_extend he' h1).comp 0 (hγ₁ 0))).of_le
        (by simp)
    have hγ2_cd : ContDiffAt ℝ k (e'.extend IN ∘ γ₂) 0 :=
      (contMDiffAt_iff_contDiffAt.mp ((e'.contMDiffAt_extend he' h2).comp 0 (hγ₂ 0))).of_le
        (by simp)
    have h0' := h f hf k hk
    rw [iteratedDeriv_sub_apply_of_contDiffAt ((hf.comp hγ₁).contDiff.contDiffAt.of_le (by simp))
      ((hf.comp hγ₂).contDiff.contDiffAt.of_le (by simp)), sub_eq_zero,
      (hev1.iteratedDeriv k).eq_of_nhds, (hev2.iteratedDeriv k).eq_of_nhds] at h0'
    change iteratedDeriv k (L.toContinuousLinearMap ∘ (e'.extend IN ∘ γ₁)) 0 =
      iteratedDeriv k (L.toContinuousLinearMap ∘ (e'.extend IN ∘ γ₂)) 0 at h0'
    rw [iteratedDeriv_comp_continuousLinearMap L.toContinuousLinearMap hγ1_cd,
      iteratedDeriv_comp_continuousLinearMap L.toContinuousLinearMap hγ2_cd, ← sub_eq_zero,
      ← map_sub] at h0'
    exact hnorm_ne (hL.2.symm.trans h0')
  · rintro ⟨h0, hderiv⟩ f hf k hk
    have h2 : γ₂ 0 ∈ e'.source := h0 ▸ h1
    let F_rep : F' → ℝ := f ∘ (e'.extend IN).symm
    have hF_smooth : ContDiffAt ℝ k F_rep (e'.extend IN (γ₁ 0)) :=
      (contDiffAt_comp_extend_symm he' h1 (hf.contMDiffAt)).of_le (by simp)
    have hF_smooth2 : ContDiffAt ℝ k F_rep ((e'.extend IN ∘ γ₂) 0) := by
      simpa only [Function.comp_apply, ← h0] using hF_smooth
    have hev_src1 : ∀ᶠ t in 𝓝 (0 : ℝ), γ₁ t ∈ e'.source :=
      hγ₁.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds h1)
    have hev_src2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ₂ t ∈ e'.source :=
      hγ₂.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds h2)
    have hev1 : f ∘ γ₁ =ᶠ[𝓝 (0 : ℝ)] (F_rep ∘ (e'.extend IN ∘ γ₁)) := by
      filter_upwards [hev_src1] with t ht
      simp only [Function.comp_apply, F_rep, e'.extend_left_inv ht]
    have hev2 : f ∘ γ₂ =ᶠ[𝓝 (0 : ℝ)] (F_rep ∘ (e'.extend IN ∘ γ₂)) := by
      filter_upwards [hev_src2] with t ht
      simp only [Function.comp_apply, F_rep, e'.extend_left_inv ht]
    have hγ1_cd : ContDiffAt ℝ k (e'.extend IN ∘ γ₁) 0 :=
      (contMDiffAt_iff_contDiffAt.mp ((e'.contMDiffAt_extend he' h1).comp 0 (hγ₁ 0))).of_le
        (by simp)
    have hγ2_cd : ContDiffAt ℝ k (e'.extend IN ∘ γ₂) 0 :=
      (contMDiffAt_iff_contDiffAt.mp ((e'.contMDiffAt_extend he' h2).comp 0 (hγ₂ 0))).of_le
        (by simp)
    rw [iteratedDeriv_sub_apply_of_contDiffAt ((hf.comp hγ₁).contDiff.contDiffAt.of_le (by simp))
      ((hf.comp hγ₂).contDiff.contDiffAt.of_le (by simp)), sub_eq_zero,
      (hev1.iteratedDeriv k).eq_of_nhds, (hev2.iteratedDeriv k).eq_of_nhds,
      iteratedDeriv_comp_eq_sum_orderedFinpartition hF_smooth hγ1_cd,
      iteratedDeriv_comp_eq_sum_orderedFinpartition hF_smooth2 hγ2_cd]
    simp only [Function.comp_apply, h0]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    ext j
    exact hderiv (c.partSize j) ((c.partSize_le j).trans hk)

omit [IsManifold IM ∞ M] in
/-- Chart characterization of `HasSameJetAt` in arbitrary maximal-atlas charts `e` at `x` and `e'`
at `φ x`. -/
theorem hasSameJetAt_iff_extend
    {r : ℕ} {x : M} {f g : M → N}
    (hf : ContMDiff IM IN ∞ f) (hg : ContMDiff IM IN ∞ g)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (hx : x ∈ e.source)
    {e' : OpenPartialHomeomorph N G} (he' : e' ∈ IsManifold.maximalAtlas IN ∞ N)
    (hfx : f x ∈ e'.source) :
    HasSameJetAt IM IN r x f g ↔
      f x = g x ∧
        ∀ k ≤ r,
          iteratedFDeriv ℝ k (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM x) =
            iteratedFDeriv ℝ k (e'.extend IN ∘ g ∘ (e.extend IM).symm) (e.extend IM x) := by
  let Φ : E → F' := e'.extend IN ∘ f ∘ (e.extend IM).symm
  let Ψ : E → F' := e'.extend IN ∘ g ∘ (e.extend IM).symm
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (e.extend IM x) :=
    contDiffAt_writtenInExtend (hf x) he hx he' hfx
  constructor
  · intro h
    have h0 : f x = g x := eq_at_of_hasSameJetAt h
    have hgx : g x ∈ e'.source := h0 ▸ hfx
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ (e.extend IM x) :=
      contDiffAt_writtenInExtend (hg x) he hx he' hgx
    refine ⟨h0, fun k hk ↦ ?_⟩
    rw [← sub_eq_zero, ← iteratedFDeriv_sub_apply (hΦ_cd.of_le (by simp)) (hΨ_cd.of_le (by simp))]
    refine iteratedFDeriv_eq_zero_of_diag_eq_zero (hΦ_cd.sub hΨ_cd) fun w ↦ ?_
    obtain ⟨γ, hγ_smooth, hγ0, hγ_ev⟩ := exists_smooth_curve_eventuallyEq_extend_symm he hx w
    have hcontact := (hasCurveContact_iff_extend (hf.comp hγ_smooth) (hg.comp hγ_smooth) he'
      (by simpa [hγ0] using hfx)).mp (h γ hγ_smooth hγ0)
    have hdk := hcontact.2 k hk
    have h_ev1 : (e'.extend IN ∘ f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ Φ (e.extend IM x + t • w) := by
      have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source :=
        hγ_smooth.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hγ0 ▸ hx))
      filter_upwards [hsrc, hγ_ev] with t ht hγt
      simp only [Function.comp_apply, Φ]
      rw [← hγt, Function.comp_apply, e.extend_left_inv ht]
    have h_ev2 : (e'.extend IN ∘ g ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ Ψ (e.extend IM x + t • w) := by
      have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source :=
        hγ_smooth.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hγ0 ▸ hx))
      filter_upwards [hsrc, hγ_ev] with t ht hγt
      simp only [Function.comp_apply, Ψ]
      rw [← hγt, Function.comp_apply, e.extend_left_inv ht]
    rw [(h_ev1.iteratedDeriv k).eq_of_nhds, (h_ev2.iteratedDeriv k).eq_of_nhds,
      iteratedDeriv_comp_line (hΦ_cd.of_le (by simp)),
      iteratedDeriv_comp_line (hΨ_cd.of_le (by simp))] at hdk
    rw [iteratedFDeriv_sub_apply (hΦ_cd.of_le (by simp)) (hΨ_cd.of_le (by simp)),
      sub_apply, sub_eq_zero]
    exact hdk
  · rintro ⟨h0, hderiv⟩ γ hγ_smooth hγ0
    have hgx : g x ∈ e'.source := h0 ▸ hfx
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ (e.extend IM x) :=
      contDiffAt_writtenInExtend (hg x) he hx he' hgx
    refine (hasCurveContact_iff_extend (hf.comp hγ_smooth) (hg.comp hγ_smooth) he'
      (by simpa [hγ0] using hfx)).mpr ⟨by simp [hγ0, h0], fun k hk ↦ ?_⟩
    have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source :=
      hγ_smooth.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hγ0 ▸ hx))
    have h_ev1 : (e'.extend IN ∘ f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] Φ ∘ (e.extend IM ∘ γ) := by
      filter_upwards [hsrc] with t ht
      simp only [Function.comp_apply, Φ, e.extend_left_inv ht]
    have h_ev2 : (e'.extend IN ∘ g ∘ γ) =ᶠ[𝓝 (0 : ℝ)] Ψ ∘ (e.extend IM ∘ γ) := by
      filter_upwards [hsrc] with t ht
      simp only [Function.comp_apply, Ψ, e.extend_left_inv ht]
    have hγe_cd : ContDiffAt ℝ k (e.extend IM ∘ γ) 0 :=
      (contMDiffAt_iff_contDiffAt.mp
        ((e.contMDiffAt_extend he (hγ0 ▸ hx)).comp 0 (hγ_smooth 0))).of_le (by simp)
    have hΦ_k : ContDiffAt ℝ k Φ (e.extend IM (γ 0)) := by
      simpa only [hγ0] using hΦ_cd.of_le (by simp)
    have hΨ_k : ContDiffAt ℝ k Ψ (e.extend IM (γ 0)) := by
      simpa only [hγ0] using hΨ_cd.of_le (by simp)
    rw [(h_ev1.iteratedDeriv k).eq_of_nhds, (h_ev2.iteratedDeriv k).eq_of_nhds,
      iteratedDeriv_comp_eq_sum_orderedFinpartition hΦ_k hγe_cd,
      iteratedDeriv_comp_eq_sum_orderedFinpartition hΨ_k hγe_cd]
    simp only [Function.comp_apply, hγ0]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hderiv c.length (c.length_le.trans hk)]

/-- Chart characterization of `HasSameJetAt` for manifolds modelled directly on vector spaces `E`
and `F'` with `IM = 𝓘(ℝ, E)` and `IN = 𝓘(ℝ, F')`, in raw charts `e : OpenPartialHomeomorph M E`
and `e' : OpenPartialHomeomorph N F'`. -/
theorem hasSameJetAt_iff_chart
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℝ, F') ∞ N']
    [T2Space N']
    {r : ℕ} {x : M'} {f g : M' → N'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F') ∞ f) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F') ∞ g)
    {e : OpenPartialHomeomorph M' E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M')
    (hx : x ∈ e.source)
    {e' : OpenPartialHomeomorph N' F'} (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, F') ∞ N')
    (hfx : f x ∈ e'.source) :
    HasSameJetAt 𝓘(ℝ, E) 𝓘(ℝ, F') r x f g ↔
      f x = g x ∧
        ∀ k ≤ r,
          iteratedFDeriv ℝ k (e' ∘ f ∘ e.symm) (e x) =
            iteratedFDeriv ℝ k (e' ∘ g ∘ e.symm) (e x) := by
  simpa using hasSameJetAt_iff_extend (IM := 𝓘(ℝ, E)) (IN := 𝓘(ℝ, F')) hf hg he hx he' hfx

/-- Preferred-chart characterization of `HasSameJetAt` in `extChartAt IM x` and
`extChartAt IN (f x)`. -/
theorem hasSameJetAt_iff_extChartAt
    {r : ℕ} {x : M} {f g : M → N}
    (hf : ContMDiff IM IN ∞ f) (hg : ContMDiff IM IN ∞ g) :
    HasSameJetAt IM IN r x f g ↔
      f x = g x ∧
        ∀ k ≤ r,
          iteratedFDeriv ℝ k (extChartAt IN (f x) ∘ f ∘ (extChartAt IM x).symm)
              (extChartAt IM x x) =
            iteratedFDeriv ℝ k (extChartAt IN (f x) ∘ g ∘ (extChartAt IM x).symm)
              (extChartAt IM x x) :=
  hasSameJetAt_iff_extend hf hg (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source H x)
    (IsManifold.chart_mem_maximalAtlas (f x)) (mem_chart_source G (f x))

end JetChartCharacterization

end RJets

end ContactAndJets

/-! ### $(1, r)$-covelocity space $T_x^{r*} M := J_x^r(M, \mathbb{R})_0$ -/

section Covelocity

section AlgebraicStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The $(1, r)$-covelocity space $T_x^{r*} M := J_x^r(M, \mathbb{R})_0$ at $x \in M$, consisting
of all $r$-jets of smooth real-valued functions on $M$ at $x$ with target $0 \in \mathbb{R}$. -/
abbrev CovelocitySpace (IM : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (r : ℕ) (x : M) : Type _ :=
  { j : JetAt IM 𝓘(ℝ, ℝ) (M := M) (N := ℝ) r x // jetAtTarget j = 0 }

variable {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Construct an element of `CovelocitySpace IM r x` from a bundled smooth function
`f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯` satisfying `f x = 0`. -/
@[expose]
noncomputable def covelocityMk (r : ℕ) {x : M} (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    CovelocitySpace IM r x :=
  ⟨jetAt IM 𝓘(ℝ, ℝ) r x f, by simp [hf]⟩

/-- Defining formula for `Manifold.covelocityMk`. -/
theorem covelocityMk_def (r : ℕ) {x : M} (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    (covelocityMk r f hf).val = jetAt IM 𝓘(ℝ, ℝ) r x f := rfl

@[simp]
theorem covelocityMk_val (r : ℕ) {x : M} (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    (covelocityMk r f hf).val = jetAt IM 𝓘(ℝ, ℝ) r x f := rfl

@[simp]
theorem covelocityMk_eq_iff (r : ℕ) {x : M} (f g : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : f x = 0) (hg : g x = 0) :
    covelocityMk r f hf = covelocityMk r g hg ↔ HasSameJetAt IM 𝓘(ℝ, ℝ) r x f g := by
  rw [Subtype.ext_iff, covelocityMk_val, covelocityMk_val, jetAt_eq_iff]

/-- Every covelocity `u : CovelocitySpace IM r x` is represented by a smooth function vanishing at
`x`. -/
theorem covelocityMk_surjective {r : ℕ} {x : M} (u : CovelocitySpace IM r x) :
    ∃ (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0), covelocityMk r f hf = u := by
  rcases u with ⟨j, hj⟩
  refine Quotient.inductionOn j (fun f hf ↦ ?_) hj
  have hf' : f x = 0 := hf
  exact ⟨f, hf', rfl⟩

theorem hasSameJetAt_add {r : ℕ} {x : M}
    {f₁ f₂ g₁ g₂ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf : HasSameJetAt IM 𝓘(ℝ, ℝ) r x f₁ f₂) (hg : HasSameJetAt IM 𝓘(ℝ, ℝ) r x g₁ g₂) :
    HasSameJetAt IM 𝓘(ℝ, ℝ) r x (f₁ + g₁ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯)
      (f₂ + g₂ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) := by
  intro γ hγ h0
  have hf' := (hasCurveContact_real_iff (f₁.contMDiff.comp hγ) (f₂.contMDiff.comp hγ)).mp
    (hf γ hγ h0)
  have hg' := (hasCurveContact_real_iff (g₁.contMDiff.comp hγ) (g₂.contMDiff.comp hγ)).mp
    (hg γ hγ h0)
  refine (hasCurveContact_real_iff ((f₁ + g₁).contMDiff.comp hγ)
    ((f₂ + g₂).contMDiff.comp hγ)).mpr fun k hk ↦ ?_
  have h1 : ⇑(f₁ + g₁) ∘ γ = (⇑f₁ ∘ γ) + (⇑g₁ ∘ γ) := rfl
  have h2 : ⇑(f₂ + g₂) ∘ γ = (⇑f₂ ∘ γ) + (⇑g₂ ∘ γ) := rfl
  rw [h1, h2,
    iteratedDeriv_add (((f₁.contMDiff.comp hγ).contDiff.of_le (by simp)).contDiffAt)
      (((g₁.contMDiff.comp hγ).contDiff.of_le (by simp)).contDiffAt),
    iteratedDeriv_add (((f₂.contMDiff.comp hγ).contDiff.of_le (by simp)).contDiffAt)
      (((g₂.contMDiff.comp hγ).contDiff.of_le (by simp)).contDiffAt),
    hf' k hk, hg' k hk]

theorem hasSameJetAt_neg {r : ℕ} {x : M} {f₁ f₂ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf : HasSameJetAt IM 𝓘(ℝ, ℝ) r x f₁ f₂) :
    HasSameJetAt IM 𝓘(ℝ, ℝ) r x (-f₁ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (-f₂ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) := by
  intro γ hγ h0
  have hf' := (hasCurveContact_real_iff (f₁.contMDiff.comp hγ) (f₂.contMDiff.comp hγ)).mp
    (hf γ hγ h0)
  refine (hasCurveContact_real_iff ((-f₁).contMDiff.comp hγ) ((-f₂).contMDiff.comp hγ)).mpr
    fun k hk ↦ ?_
  have h1 : ⇑(-f₁) ∘ γ = -(⇑f₁ ∘ γ) := rfl
  have h2 : ⇑(-f₂) ∘ γ = -(⇑f₂ ∘ γ) := rfl
  rw [h1, h2, iteratedDeriv_neg, iteratedDeriv_neg, hf' k hk]

theorem hasSameJetAt_smul {r : ℕ} {x : M} (a : ℝ) {f₁ f₂ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf : HasSameJetAt IM 𝓘(ℝ, ℝ) r x f₁ f₂) :
    HasSameJetAt IM 𝓘(ℝ, ℝ) r x (a • f₁ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯)
      (a • f₂ : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) := by
  intro γ hγ h0
  have hf' := (hasCurveContact_real_iff (f₁.contMDiff.comp hγ) (f₂.contMDiff.comp hγ)).mp
    (hf γ hγ h0)
  refine (hasCurveContact_real_iff ((a • f₁).contMDiff.comp hγ) ((a • f₂).contMDiff.comp hγ)).mpr
    fun k hk ↦ ?_
  have h1 : ⇑(a • f₁) ∘ γ = fun t ↦ a * (⇑f₁ ∘ γ) t := rfl
  have h2 : ⇑(a • f₂) ∘ γ = fun t ↦ a * (⇑f₂ ∘ γ) t := rfl
  rw [h1, h2, iteratedDeriv_const_mul_field a (⇑f₁ ∘ γ), iteratedDeriv_const_mul_field a (⇑f₂ ∘ γ),
    hf' k hk]

/-- Additive group structure on `CovelocitySpace IM r x` induced by pointwise operations on smooth
representatives (`j_x^r f + j_x^r g = j_x^r (f + g)`). -/
noncomputable instance instAddCommGroupCovelocitySpace (IM : ModelWithCorners ℝ E H)
    (r : ℕ) (x : M) :
    AddCommGroup (CovelocitySpace IM r x) where
  zero := covelocityMk r 0 rfl
  add u v := ⟨Quotient.lift₂ (fun f g ↦ jetAt IM 𝓘(ℝ, ℝ) r x (f + g))
    (fun _ _ _ _ hf hg ↦ jetAt_eq_iff.mpr (hasSameJetAt_add hf hg)) u.val v.val, by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
      change jetAtTarget (jetAt IM 𝓘(ℝ, ℝ) r x (f + g)) = 0
      simp [hf, hg]⟩
  neg u := ⟨Quotient.lift (fun f ↦ jetAt IM 𝓘(ℝ, ℝ) r x (-f))
    (fun _ _ hf ↦ jetAt_eq_iff.mpr (hasSameJetAt_neg hf)) u.val, by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      change jetAtTarget (jetAt IM 𝓘(ℝ, ℝ) r x (-f)) = 0
      simp [hf]⟩
  sub u v := ⟨Quotient.lift₂ (fun f g ↦ jetAt IM 𝓘(ℝ, ℝ) r x (f - g))
    (fun _ _ _ _ (hf : HasSameJetAt IM 𝓘(ℝ, ℝ) r x _ _)
        (hg : HasSameJetAt IM 𝓘(ℝ, ℝ) r x _ _) ↦ jetAt_eq_iff.mpr (by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact hasSameJetAt_add hf (hasSameJetAt_neg hg))) u.val v.val, by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
      change jetAtTarget (jetAt IM 𝓘(ℝ, ℝ) r x (f - g)) = 0
      simp [hf, hg]⟩
  nsmul n u := ⟨Quotient.lift (fun f ↦ jetAt IM 𝓘(ℝ, ℝ) r x ((n : ℝ) • f))
    (fun _ _ hf ↦ jetAt_eq_iff.mpr (hasSameJetAt_smul (n : ℝ) hf)) u.val, by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      change jetAtTarget (jetAt IM 𝓘(ℝ, ℝ) r x ((n : ℝ) • f)) = 0
      simp [hf]⟩
  zsmul n u := ⟨Quotient.lift (fun f ↦ jetAt IM 𝓘(ℝ, ℝ) r x ((n : ℝ) • f))
    (fun _ _ hf ↦ jetAt_eq_iff.mpr (hasSameJetAt_smul (n : ℝ) hf)) u.val, by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      change jetAtTarget (jetAt IM 𝓘(ℝ, ℝ) r x ((n : ℝ) • f)) = 0
      simp [hf]⟩
  add_assoc u v w := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
    rcases covelocityMk_surjective w with ⟨h, hh, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (add_assoc f g h))
  zero_add u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (zero_add f))
  add_zero u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (add_zero f))
  nsmul_zero u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    refine Subtype.ext ?_
    change jetAt IM 𝓘(ℝ, ℝ) r x (((0 : ℕ) : ℝ) • f) = jetAt IM 𝓘(ℝ, ℝ) r x 0
    simp
  nsmul_succ n u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    refine Subtype.ext ?_
    change jetAt IM 𝓘(ℝ, ℝ) r x (((n + 1 : ℕ) : ℝ) • f) =
      jetAt IM 𝓘(ℝ, ℝ) r x (((n : ℝ) • f) + f)
    push_cast; rw [add_smul, one_smul]
  zsmul_zero' u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    refine Subtype.ext ?_
    change jetAt IM 𝓘(ℝ, ℝ) r x (((0 : ℤ) : ℝ) • f) = jetAt IM 𝓘(ℝ, ℝ) r x 0
    simp
  zsmul_succ' n u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    refine Subtype.ext ?_
    change jetAt IM 𝓘(ℝ, ℝ) r x ((((n.succ : ℕ) : ℤ) : ℝ) • f) =
      jetAt IM 𝓘(ℝ, ℝ) r x ((((n : ℤ) : ℝ) • f) + f)
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    refine Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (ContMDiffMap.ext fun y ↦ ?_))
    change ((Int.negSucc n : ℤ) : ℝ) * f y = -((((n.succ : ℕ) : ℤ) : ℝ) * f y)
    simp only [Int.negSucc_eq, Nat.succ_eq_add_one, Int.cast_neg, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one]
    ring
  sub_eq_add_neg u v := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (sub_eq_add_neg f g))
  neg_add_cancel u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (neg_add_cancel f))
  add_comm u v := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (add_comm f g))

/-- Real vector-space structure on `CovelocitySpace IM r x` induced by scalar multiplication on
smooth representatives (`a • j_x^r f = j_x^r (a • f)`). -/
noncomputable instance instModuleRealCovelocitySpace (IM : ModelWithCorners ℝ E H)
    (r : ℕ) (x : M) :
    Module ℝ (CovelocitySpace IM r x) where
  smul a u := ⟨Quotient.lift (fun f ↦ jetAt IM 𝓘(ℝ, ℝ) r x (a • f))
    (fun _ _ hf ↦ jetAt_eq_iff.mpr (hasSameJetAt_smul a hf)) u.val, by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      change jetAtTarget (jetAt IM 𝓘(ℝ, ℝ) r x (a • f)) = 0
      simp [hf]⟩
  one_smul u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (one_smul ℝ f))
  mul_smul a b u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (mul_smul a b f))
  smul_zero a := Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (smul_zero a))
  smul_add a u v := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (smul_add a f g))
  add_smul a b u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (add_smul a b f))
  zero_smul u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext (congrArg (jetAt IM 𝓘(ℝ, ℝ) r x) (zero_smul ℝ f))

@[simp]
theorem covelocityMk_zero (r : ℕ) (x : M) :
    covelocityMk r (0 : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) rfl = (0 : CovelocitySpace IM r x) := rfl

@[simp]
theorem covelocityMk_add (r : ℕ) {x : M} (f g : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : f x = 0) (hg : g x = 0) :
    covelocityMk r f hf + covelocityMk r g hg =
      covelocityMk r (f + g) (by simp [hf, hg]) := Subtype.ext rfl

@[simp]
theorem covelocityMk_neg (r : ℕ) {x : M} (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    -covelocityMk r f hf = covelocityMk r (-f) (by simp [hf]) := Subtype.ext rfl

@[simp]
theorem covelocityMk_sub (r : ℕ) {x : M} (f g : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : f x = 0) (hg : g x = 0) :
    covelocityMk r f hf - covelocityMk r g hg =
      covelocityMk r (f - g) (by simp [hf, hg]) := Subtype.ext rfl

@[simp]
theorem covelocityMk_smul (r : ℕ) {x : M} (a : ℝ) (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    a • covelocityMk r f hf = covelocityMk r (a • f) (by simp [hf]) := Subtype.ext rfl

end AlgebraicStructure

section Pullback

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

/-- Bundle a `ContMDiff I₁ I₂ n` map `φ : M₁ → M₂` as an element of `C^n⟮I₁, M₁; I₂, M₂⟯`. -/
abbrev contMDiffMapMk (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    {n : WithTop ℕ∞} (φ : M₁ → M₂) (hφ : ContMDiff I₁ I₂ n φ) : C^n⟮I₁, M₁; I₂, M₂⟯ :=
  ⟨φ, hφ⟩

/-- The pullback linear map `λ(j_x^r φ) : T_{φ(x)}^{r*} M₂ →ₗ[ℝ] T_x^{r*} M₁` on covelocity spaces
induced by pre-composing real-valued functions with a smooth map `φ : M₁ → M₂`. -/
@[expose]
noncomputable def covelocityPullback (I₁ : ModelWithCorners ℝ E₁ H₁)
    (I₂ : ModelWithCorners ℝ E₂ H₂) (r : ℕ) (x : M₁) (φ : M₁ → M₂) (hφ : ContMDiff I₁ I₂ ∞ φ) :
    CovelocitySpace I₂ r (φ x) →ₗ[ℝ] CovelocitySpace I₁ r x where
  toFun u := ⟨Quotient.lift
    (fun f : C^∞⟮I₂, M₂; 𝓘(ℝ, ℝ), ℝ⟯ ↦
      jetAt I₁ 𝓘(ℝ, ℝ) r x (f.comp (contMDiffMapMk I₁ I₂ φ hφ)))
    (fun f g (hfg : HasSameJetAt I₂ 𝓘(ℝ, ℝ) r (φ x) f g) ↦ jetAt_eq_iff.mpr
      (HasSameJetAt.comp (M₁ := M₁) (M₂ := M₂) (M₃ := ℝ) hφ hφ f.contMDiff g.contMDiff
        (hasSameJetAt_refl (IM := I₁) (IN := I₂) r x φ) hfg)) u.val, by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      change jetAtTarget (jetAt I₁ 𝓘(ℝ, ℝ) r x (f.comp (contMDiffMapMk I₁ I₂ φ hφ))) = 0
      simp [hf]⟩
  map_add' u v := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
    exact Subtype.ext rfl
  map_smul' a u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    exact Subtype.ext rfl

@[simp]
theorem covelocityPullback_covelocityMk
    {r : ℕ} {x : M₁} {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ)
    (f : C^∞⟮I₂, M₂; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f (φ x) = 0) :
    covelocityPullback I₁ I₂ r x φ hφ (covelocityMk r f hf) =
      covelocityMk r (f.comp (contMDiffMapMk I₁ I₂ φ hφ))
        (show (f.comp (contMDiffMapMk I₁ I₂ φ hφ)) x = 0 from hf) :=
  Subtype.ext rfl

/-- Pullback of covelocities along the identity map is the identity linear map. -/
@[simp]
theorem covelocityPullback_id (r : ℕ) (x : M₁) :
    covelocityPullback I₁ I₁ r x (id : M₁ → M₁) contMDiff_id = LinearMap.id := by
  refine LinearMap.ext fun u ↦ ?_
  rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
  rw [covelocityPullback_covelocityMk, LinearMap.id_apply]
  exact (covelocityMk_eq_iff r _ _ _ _).mpr (hasSameJetAt_refl r x f)

/-- Pullback of covelocities is contravariant under composition:
`covelocityPullback ... (ψ ∘ φ) = covelocityPullback ... φ ∘ₗ covelocityPullback ... ψ`. -/
theorem covelocityPullback_comp {r : ℕ} {x : M₁} {φ : M₁ → M₂} {ψ : M₂ → M₃}
    (hφ : ContMDiff I₁ I₂ ∞ φ) (hψ : ContMDiff I₂ I₃ ∞ ψ) :
    covelocityPullback I₁ I₃ r x (ψ ∘ φ) (hψ.comp hφ) =
      (covelocityPullback I₁ I₂ r x φ hφ).comp (covelocityPullback I₂ I₃ r (φ x) ψ hψ) := by
  refine LinearMap.ext fun u ↦ ?_
  rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
  rw [covelocityPullback_covelocityMk, LinearMap.comp_apply, covelocityPullback_covelocityMk,
    covelocityPullback_covelocityMk]
  exact (covelocityMk_eq_iff r _ _ _ _).mpr (hasSameJetAt_refl r x _)

/-- `covelocityPullback I₁ I₂ r x φ hφ` depends only on the `r`-jet of `φ` at `x`. -/
theorem covelocityPullback_congr_of_eq {r : ℕ} {x : M₁} {φ ψ : M₁ → M₂}
    (hφ : ContMDiff I₁ I₂ ∞ φ) (hψ : ContMDiff I₁ I₂ ∞ ψ)
    (hjet : HasSameJetAt I₁ I₂ r x φ ψ) (hx : φ x = ψ x) :
    covelocityPullback I₁ I₂ r x φ hφ =
      (covelocityPullback I₁ I₂ r x ψ hψ).comp
        (hx ▸ LinearMap.id : CovelocitySpace I₂ r (φ x) →ₗ[ℝ] CovelocitySpace I₂ r (ψ x)) := by
  have haux : ∀ (y : M₂) (hy : φ x = y)
      (L : CovelocitySpace I₂ r y →ₗ[ℝ] CovelocitySpace I₁ r x),
      (∀ (f : C^∞⟮I₂, M₂; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f y = 0),
        L (covelocityMk r f hf) =
          covelocityMk r (f.comp (contMDiffMapMk I₁ I₂ φ hφ))
            (by change f (φ x) = 0; rw [hy]; exact hf)) →
      covelocityPullback I₁ I₂ r x φ hφ =
        L.comp (hy ▸ LinearMap.id : CovelocitySpace I₂ r (φ x) →ₗ[ℝ] CovelocitySpace I₂ r y) := by
    rintro _ rfl L hL
    refine LinearMap.ext fun u ↦ ?_
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rw [covelocityPullback_covelocityMk, LinearMap.comp_apply, LinearMap.id_apply, hL f hf]
  refine haux (ψ x) hx (covelocityPullback I₁ I₂ r x ψ hψ) fun f hf ↦ ?_
  rw [covelocityPullback_covelocityMk]
  exact (covelocityMk_eq_iff r _ _ _ _).mpr (hasSameJetAt_symm
    (HasSameJetAt.comp (M₁ := M₁) (M₂ := M₂) (M₃ := ℝ)
      hφ hψ f.contMDiff f.contMDiff hjet
      (hasSameJetAt_refl (IM := I₂) (IN := 𝓘(ℝ, ℝ)) r (φ x) f)))

end Pullback

end Covelocity

/-! ### $r$-th order tangent space $T_x^{(r)} M := (T_x^{r*} M)^*$ and $r$-th order derivative -/

section HigherTangent

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃]

/-- The $r$-th order tangent space $T_x^{(r)} M := (T_x^{r*} M)^*$ at $x \in M$, defined as the
algebraic dual `Module.Dual ℝ (CovelocitySpace IM r x)`. -/
abbrev HigherTangentSpace (IM : ModelWithCorners ℝ E₁ H₁)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] (r : ℕ) (x : M) : Type _ :=
  Module.Dual ℝ (CovelocitySpace IM r x)

variable {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

/-- The $r$-th order derivative $D_x^{(r)} \phi := (\lambda(j_x^r \phi))^* : T_x^{(r)} M_1 \to
T_{\phi(x)}^{(r)} M_2$ of a smooth map $\phi : M_1 \to M_2$ at $x \in M_1$. -/
@[expose]
noncomputable def higherDerivAt (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (r : ℕ) (x : M₁) (φ : M₁ → M₂) (hφ : ContMDiff I₁ I₂ ∞ φ) :
    HigherTangentSpace I₁ r x →ₗ[ℝ] HigherTangentSpace I₂ r (φ x) :=
  LinearMap.dualMap (covelocityPullback I₁ I₂ r x φ hφ)

/-- Defining formula for `Manifold.higherDerivAt`. -/
theorem higherDerivAt_def (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (r : ℕ) (x : M₁) (φ : M₁ → M₂) (hφ : ContMDiff I₁ I₂ ∞ φ) :
    higherDerivAt I₁ I₂ r x φ hφ = LinearMap.dualMap (covelocityPullback I₁ I₂ r x φ hφ) := rfl

@[simp]
theorem higherDerivAt_apply {r : ℕ} {x : M₁} {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ)
    (v : HigherTangentSpace I₁ r x) (u : CovelocitySpace I₂ r (φ x)) :
    higherDerivAt I₁ I₂ r x φ hφ v u = v (covelocityPullback I₁ I₂ r x φ hφ u) := rfl

/-- Functoriality on identity: $D_x^{(r)} \mathrm{id} = \mathrm{id}$. -/
@[simp]
theorem higherDerivAt_id (r : ℕ) (x : M₁) :
    higherDerivAt I₁ I₁ r x (id : M₁ → M₁) contMDiff_id = LinearMap.id := by
  ext v u; simp

/-- Covariant functoriality ($r$-th order chain rule):
$D_x^{(r)} (\psi \circ \phi) = D_{\phi(x)}^{(r)} \psi \circ D_x^{(r)} \phi$. -/
theorem higherDerivAt_comp {r : ℕ} {x : M₁} {φ : M₁ → M₂} {ψ : M₂ → M₃}
    (hφ : ContMDiff I₁ I₂ ∞ φ) (hψ : ContMDiff I₂ I₃ ∞ ψ) :
    higherDerivAt I₁ I₃ r x (ψ ∘ φ) (hψ.comp hφ) =
      (higherDerivAt I₂ I₃ r (φ x) ψ hψ).comp (higherDerivAt I₁ I₂ r x φ hφ) := by
  rw [higherDerivAt_def, higherDerivAt_def, higherDerivAt_def, covelocityPullback_comp hφ hψ,
    LinearMap.dualMap_comp_dualMap]

/-- `higherDerivAt I₁ I₂ r x φ hφ` depends only on the `r`-jet of `φ` at `x`. -/
theorem higherDerivAt_congr_of_eq {r : ℕ} {x : M₁} {φ ψ : M₁ → M₂}
    (hφ : ContMDiff I₁ I₂ ∞ φ) (hψ : ContMDiff I₁ I₂ ∞ ψ)
    (hjet : HasSameJetAt I₁ I₂ r x φ ψ) (hx : φ x = ψ x) :
    (hx ▸ higherDerivAt I₁ I₂ r x φ hφ :
        HigherTangentSpace I₁ r x →ₗ[ℝ] HigherTangentSpace I₂ r (ψ x)) =
      higherDerivAt I₁ I₂ r x ψ hψ := by
  have haux : ∀ (y : M₂) (hy : φ x = y)
      (D : HigherTangentSpace I₁ r x →ₗ[ℝ] HigherTangentSpace I₂ r y)
      (P : CovelocitySpace I₂ r y →ₗ[ℝ] CovelocitySpace I₁ r x),
      D = LinearMap.dualMap P →
      covelocityPullback I₁ I₂ r x φ hφ =
        P.comp (hy ▸ LinearMap.id : CovelocitySpace I₂ r (φ x) →ₗ[ℝ] CovelocitySpace I₂ r y) →
      (hy ▸ higherDerivAt I₁ I₂ r x φ hφ :
          HigherTangentSpace I₁ r x →ₗ[ℝ] HigherTangentSpace I₂ r y) = D := by
    rintro _ rfl D P rfl hP
    ext v u
    simpa using congrArg (fun p ↦ v (p u)) hP
  exact haux (ψ x) hx (higherDerivAt I₁ I₂ r x ψ hψ) (covelocityPullback I₁ I₂ r x ψ hψ)
    (higherDerivAt_def I₁ I₂ r x ψ hψ) (covelocityPullback_congr_of_eq hφ hψ hjet hx)

private theorem cast_covelocityMk {r : ℕ} {x z : M₁} (hz : x = z)
    (f : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) (hfz : f z = 0) :
    (hz ▸ LinearMap.id : CovelocitySpace I₁ r x →ₗ[ℝ] CovelocitySpace I₁ r z)
        (covelocityMk r f hf) = covelocityMk r f hfz := by
  subst hz; rfl

/-- The linear isomorphism $D_x^{(r)} \phi : T_x^{(r)} M_1 \simeq_{\mathbb{R}} T_{\phi(x)}^{(r)}
M_2$ induced by a smooth diffeomorphism $\phi : M_1 \simeq_m^\infty M_2$. -/
@[expose]
noncomputable def higherDerivEquivAt (r : ℕ) (x : M₁) (φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂) :
    HigherTangentSpace I₁ r x ≃ₗ[ℝ] HigherTangentSpace I₂ r (φ x) :=
  (LinearEquiv.ofLinearMap
    (covelocityPullback I₁ I₂ r x φ φ.contMDiff)
    ((covelocityPullback I₂ I₁ r (φ x) φ.symm φ.symm.contMDiff).comp
      ((φ.symm_apply_apply x).symm ▸ LinearMap.id :
        CovelocitySpace I₁ r x →ₗ[ℝ] CovelocitySpace I₁ r (φ.symm (φ x))))
    (by
      refine LinearMap.ext fun u ↦ ?_
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [cast_covelocityMk (φ.symm_apply_apply x).symm f hf (by rwa [φ.symm_apply_apply]),
        covelocityPullback_covelocityMk, covelocityPullback_covelocityMk]
      refine (covelocityMk_eq_iff r _ _ _ _).mpr ?_
      have hcomp : ⇑((f.comp (contMDiffMapMk I₂ I₁ φ.symm φ.symm.contMDiff)).comp
          (contMDiffMapMk I₁ I₂ φ φ.contMDiff)) = f := by ext y; simp
      rw [hcomp]
      exact hasSameJetAt_refl r x f)
    (by
      refine LinearMap.ext fun u ↦ ?_
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, covelocityPullback_covelocityMk]
      rw [cast_covelocityMk (φ.symm_apply_apply x).symm
          (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff))
          (show (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)) x = 0 from hf)
          (show (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)) (φ.symm (φ x)) = 0 by
            change f (φ (φ.symm (φ x))) = 0; rw [φ.apply_symm_apply]; exact hf),
        covelocityPullback_covelocityMk]
      refine (covelocityMk_eq_iff r _ _ _ _).mpr ?_
      have hcomp : ⇑((f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)).comp
          (contMDiffMapMk I₂ I₁ φ.symm φ.symm.contMDiff)) = f := by ext y; simp
      rw [hcomp]
      exact hasSameJetAt_refl r (φ x) f)).dualMap

@[simp]
theorem higherDerivEquivAt_apply (r : ℕ) (x : M₁) (φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂)
    (v : HigherTangentSpace I₁ r x) :
    higherDerivEquivAt r x φ v = higherDerivAt I₁ I₂ r x φ φ.contMDiff v := rfl

@[simp]
theorem higherDerivEquivAt_toLinearMap (r : ℕ) (x : M₁) (φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂) :
    (higherDerivEquivAt r x φ).toLinearMap = higherDerivAt I₁ I₂ r x φ φ.contMDiff := rfl

/-- The inverse of `higherDerivEquivAt r x φ` agrees with `higherDerivEquivAt r (φ x) φ.symm` up to
the basepoint identity `φ.symm (φ x) = x`. -/
theorem higherDerivEquivAt_symm_apply (r : ℕ) (x : M₁) (φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂)
    (w : HigherTangentSpace I₂ r (φ x)) :
    (higherDerivEquivAt r x φ).symm w =
      (φ.symm_apply_apply x ▸ higherDerivEquivAt r (φ x) φ.symm w) := by
  apply (higherDerivEquivAt r x φ).injective
  rw [LinearEquiv.apply_symm_apply]
  ext u
  rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
  rw [higherDerivEquivAt_apply, higherDerivAt_apply, covelocityPullback_covelocityMk]
  have hcast : ∀ (y : M₁) (hy : y = x) (L : HigherTangentSpace I₁ r y)
      (hfy : (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)) y = 0),
      (hy ▸ L : HigherTangentSpace I₁ r x)
          (covelocityMk r (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff))
            (show (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)) x = 0 from hf)) =
        L (covelocityMk r (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)) hfy) := by
    rintro _ rfl _ _; rfl
  rw [hcast (φ.symm (φ x)) (φ.symm_apply_apply x) (higherDerivEquivAt r (φ x) φ.symm w)
    (show (f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)) (φ.symm (φ x)) = 0 by
      change f (φ (φ.symm (φ x))) = 0; rw [φ.apply_symm_apply]; exact hf),
    higherDerivEquivAt_apply, higherDerivAt_apply, covelocityPullback_covelocityMk]
  congr 1
  refine (covelocityMk_eq_iff r _ _ _ _).mpr ?_
  have heq : ⇑((f.comp (contMDiffMapMk I₁ I₂ φ φ.contMDiff)).comp
      (contMDiffMapMk I₂ I₁ φ.symm φ.symm.contMDiff)) = f := by ext y; simp
  rw [heq]
  exact hasSameJetAt_refl r (φ x) f

end HigherTangent

end Manifold
