module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderContinuousPart

import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Grothendieck $\varepsilon$-Approximation and Solid Seminorm Approximation on Banach Lattices

This module develops Grothendieck's $\varepsilon$-approximation closure lemmas across six subset
classes and Aliprantis–Burkinshaw's solid seminorm approximation theorem:

1. **Grothendieck's $\varepsilon$-approximation lemmas** (`lem:blo-ss-grothendieck-approx`):
   - `BanachLattice.totallyBounded_of_forall_subset_add_closedBall`,
     `BanachLattice.isCompact_closure_of_forall_subset_add_closedBall`,
     `BanachLattice.isCompact_closure_toWeakSpace_of_forall_subset_add_closedBall`,
     `BanachLattice.isLimitedSet_of_forall_subset_add_closedBall`,
     `BanachLattice.isDunfordPettisSet_of_forall_subset_add_closedBall`,
     `BanachLattice.isAlmostLimitedSet_of_forall_subset_add_closedBall`,
     `BanachLattice.isAlmostOrderBoundedSet_of_forall_subset_add_closedBall`,
     `BanachLattice.isLWeaklyCompactSet_of_forall_subset_add_closedBall`.
2. **Solid seminorm approximation & L-weakly compact sets** (`thm:blo-ss-approx`):
   - `BanachLattice.exists_le_solidSeminorm_sub_posPart`,
     `BanachLattice.isLWeaklyCompactSet_iff_approx_orderContinuousPart`,
     `BanachLattice.IsLWeaklyCompactSet.isAlmostOrderBoundedSet`,
     `BanachLattice.isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet`,
     `BanachLattice.IsLWeaklyCompactSet.isCompact_closure_toWeakSpace`.

## Main declarations

- `BanachLattice.totallyBounded_of_forall_subset_add_closedBall`
- `BanachLattice.isCompact_closure_of_forall_subset_add_closedBall`
- `BanachLattice.isCompact_closure_toWeakSpace_of_forall_subset_add_closedBall`
- `BanachLattice.isLimitedSet_of_forall_subset_add_closedBall`
- `BanachLattice.isDunfordPettisSet_of_forall_subset_add_closedBall`
- `BanachLattice.isAlmostLimitedSet_of_forall_subset_add_closedBall`
- `BanachLattice.isAlmostOrderBoundedSet_of_forall_subset_add_closedBall`
- `BanachLattice.isLWeaklyCompactSet_of_forall_subset_add_closedBall`
- `BanachLattice.exists_le_solidSeminorm_sub_posPart`
- `BanachLattice.isLWeaklyCompactSet_iff_approx_orderContinuousPart`
- `BanachLattice.IsLWeaklyCompactSet.isAlmostOrderBoundedSet`
- `BanachLattice.isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet`
- `BanachLattice.IsLWeaklyCompactSet.isCompact_closure_toWeakSpace`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

namespace BanachLattice

/-! ### 1. Grothendieck's $\varepsilon$-Approximation Lemmas (`lem:blo-ss-grothendieck-approx`) -/

section GrothendieckApprox

/-- **Grothendieck's total-boundedness $\varepsilon$-approximation lemma**: if `A ⊆ X` is absorbed
within every `ε > 0` by a totally bounded set, then `A` is totally bounded. -/
theorem totallyBounded_of_forall_subset_add_closedBall {X : Type*} [SeminormedAddCommGroup X]
    {A : Set X} (h : ∀ ε > 0, ∃ K : Set X, TotallyBounded K ∧ A ⊆ K + Metric.closedBall 0 ε) :
    TotallyBounded A := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K, hK, hAK⟩ := h (ε / 3) (by positivity)
  obtain ⟨t, htfin, ht⟩ := Metric.totallyBounded_iff.mp hK (ε / 3) (by positivity)
  refine ⟨t, htfin, fun x hx ↦ ?_⟩
  obtain ⟨k, hkK, w, hw, rfl⟩ := hAK hx
  obtain ⟨y, hyt, hky⟩ := mem_iUnion₂.mp (ht hkK)
  refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hky ⊢
  rw [mem_closedBall_zero_iff] at hw
  have htri : ‖k + w - y‖ ≤ ‖k - y‖ + ‖w‖ := by
    simpa [add_sub_right_comm] using norm_add_le (k - y) w
  linarith

/-- **Grothendieck's relative norm-compactness lemma**: if `A ⊆ X` is approximated within every
`ε > 0` by a relatively compact set in a complete space, then `IsCompact (closure A)`. -/
theorem isCompact_closure_of_forall_subset_add_closedBall {X : Type*} [SeminormedAddCommGroup X]
    [CompleteSpace X] {A : Set X}
    (h : ∀ ε > 0, ∃ K : Set X, IsCompact (closure K) ∧ A ⊆ K + Metric.closedBall 0 ε) :
    IsCompact (closure A) :=
  (totallyBounded_of_forall_subset_add_closedBall fun ε hε ↦
    let ⟨K, hK, hAK⟩ := h ε hε
    ⟨K, hK.totallyBounded.subset subset_closure, hAK⟩).closure.isCompact_of_isClosed
    isClosed_closure

/-- **Grothendieck's relative weak compactness lemma** (Aliprantis–Burkinshaw Theorem 3.44 /
Diestel XIII): if `A ⊆ X` is approximated within every `ε > 0` by a relatively weakly compact set,
then `IsCompact (closure (toWeakSpace ℝ X '' A))`. -/
theorem isCompact_closure_toWeakSpace_of_forall_subset_add_closedBall {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {A : Set X}
    (h : ∀ ε > 0, ∃ K : Set X, IsCompact (closure (toWeakSpace ℝ X '' K)) ∧
      A ⊆ K + Metric.closedBall 0 ε) :
    IsCompact (closure (toWeakSpace ℝ X '' A)) := by
  have hA_bdd : Bornology.IsBounded A := by
    obtain ⟨K, hK, hAK⟩ := h 1 one_pos
    have hKbdd : Bornology.IsBounded K :=
      hK.isBounded_toWeakSpace_preimage.subset fun x hx ↦
        show toWeakSpace ℝ X x ∈ closure (toWeakSpace ℝ X '' K) from subset_closure ⟨x, hx, rfl⟩
    exact (hKbdd.add isBounded_closedBall).subset hAK
  have hpre : Bornology.IsBounded (toWeakSpace ℝ X ⁻¹' (toWeakSpace ℝ X '' A)) := by
    rwa [preimage_image_eq _ (toWeakSpace ℝ X).injective]
  refine NormedSpace.isCompact_closure_weakSpace_of_isBounded ℝ X (toWeakSpace ℝ X '' A) hpre ?_
  intro Φ hΦ
  let Φs : StrongDual ℝ (StrongDual ℝ X) := WeakDual.toStrongDual Φ
  have happrox (n : ℕ) : ∃ x : X, ‖NormedSpace.inclusionInDoubleDual ℝ X x - Φs‖ ≤
      1 / ((n : ℝ) + 1) := by
    let r : ℝ := 1 / ((n : ℝ) + 1)
    obtain ⟨K, hK, hAK⟩ := h r (by positivity)
    let JW := NormedSpace.inclusionInDoubleDualWeak ℝ X
    let W_K : Set (WeakDual ℝ (StrongDual ℝ X)) := JW '' closure (toWeakSpace ℝ X '' K)
    let B_r : Set (WeakDual ℝ (StrongDual ℝ X)) :=
      WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) r
    have hWK_compact : IsCompact W_K := hK.image JW.continuous
    have hBr_compact : IsCompact B_r :=
      WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) r
    have hsum_closed : IsClosed (W_K + B_r) := (hWK_compact.add hBr_compact).isClosed
    have hsub : JW '' (toWeakSpace ℝ X '' A) ⊆ W_K + B_r := by
      rintro _ ⟨_, ⟨a, haA, rfl⟩, rfl⟩
      obtain ⟨k, hkK, w, hw, rfl⟩ := hAK haA
      refine ⟨JW (toWeakSpace ℝ X k), ⟨toWeakSpace ℝ X k, subset_closure ⟨k, hkK, rfl⟩, rfl⟩,
        JW (toWeakSpace ℝ X w), ?_, ?_⟩
      · change WeakDual.toStrongDual (JW (toWeakSpace ℝ X w)) ∈
          Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) r
        rw [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
          StrongDual.toStrongDual_toWeakDual,
          mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ X))]
        exact (NormedSpace.double_dual_bound ℝ X w).trans (mem_closedBall_zero_iff.mp hw)
      · change JW (toWeakSpace ℝ X k) + JW (toWeakSpace ℝ X w) = JW (toWeakSpace ℝ X (k + w))
        rw [← map_add, ← map_add]
    obtain ⟨_, ⟨w₁, _, rfl⟩, ψ₂, hψ₂, hΦ_eq⟩ := closure_minimal hsub hsum_closed hΦ
    let x : X := (toWeakSpace ℝ X).symm w₁
    refine ⟨x, ?_⟩
    have hx_eq : NormedSpace.inclusionInDoubleDual ℝ X x - Φs = -WeakDual.toStrongDual ψ₂ := by
      have h1 : WeakDual.toStrongDual (JW w₁) = NormedSpace.inclusionInDoubleDual ℝ X x := rfl
      have h2 : WeakDual.toStrongDual (JW w₁ + ψ₂) = WeakDual.toStrongDual Φ :=
        congrArg WeakDual.toStrongDual hΦ_eq
      rw [map_add, h1] at h2
      change NormedSpace.inclusionInDoubleDual ℝ X x - WeakDual.toStrongDual Φ = _
      rw [← h2]; abel
    rw [hx_eq, norm_neg]
    exact (mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ X))).mp hψ₂
  choose x hx using happrox
  have hJlim : Tendsto (fun n ↦ NormedSpace.inclusionInDoubleDual ℝ X (x n)) atTop (𝓝 Φs) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hx
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hx_cauchy : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hJlim.cauchySeq ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    exact (((NormedSpace.inclusionInDoubleDualLi ℝ).isometry.dist_eq (x m) (x k)).symm).trans_lt
      (hN m hm k hk)
  obtain ⟨x₀, hx₀⟩ := CompleteSpace.complete hx_cauchy
  have hJx₀ : NormedSpace.inclusionInDoubleDual ℝ X x₀ = Φs :=
    tendsto_nhds_unique (((NormedSpace.inclusionInDoubleDual ℝ X).continuous.tendsto x₀).comp hx₀)
      hJlim
  refine ⟨toWeakSpace ℝ X x₀, WeakDual.toStrongDual.injective ?_⟩
  simpa only [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
    StrongDual.toStrongDual_toWeakDual] using hJx₀

/-- **Grothendieck's limited-set approximation lemma**: if `A ⊆ X` is absorbed within every
`ε > 0` by a limited set on a complete space, then `IsLimitedSet A`. -/
theorem isLimitedSet_of_forall_subset_add_closedBall {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {A : Set X}
    (h : ∀ ε > 0, ∃ K : Set X, IsLimitedSet K ∧ A ⊆ K + Metric.closedBall 0 ε) :
    IsLimitedSet A := by
  have hbdd : Bornology.IsBounded A := by
    obtain ⟨K, hK, hAK⟩ := h 1 one_pos
    exact (hK.isBounded.add isBounded_closedBall).subset hAK
  refine ⟨hbdd, fun f hf ε hε ↦ ?_⟩
  have hf' : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.toOrderedDual (f n)) := hf
  obtain ⟨M, hM0, hM⟩ := hf'.exists_norm_le
  let δ : ℝ := ε / (2 * (M + 1))
  obtain ⟨K, hK, hAK⟩ := h δ (div_pos hε (by positivity))
  filter_upwards [hK.2 f hf (ε / 2) (half_pos hε)] with n hn x hx
  obtain ⟨k, hkK, w, hw, rfl⟩ := hAK hx
  have hfw : |f n w| ≤ ε / 2 :=
    (((f n).le_opNorm w).trans (mul_le_mul (hM n) (mem_closedBall_zero_iff.mp hw)
      (norm_nonneg _) hM0)).trans <| by
        dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; linarith
  exact (map_add (f n) k w ▸ abs_add_le _ _).trans (by linarith [hn k hkK])

/-- **Grothendieck's Dunford–Pettis set approximation lemma**: if `A ⊆ X` is absorbed within every
`ε > 0` by a Dunford–Pettis set on a complete space, then `IsDunfordPettisSet A`. -/
theorem isDunfordPettisSet_of_forall_subset_add_closedBall {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {A : Set X}
    (h : ∀ ε > 0, ∃ K : Set X, IsDunfordPettisSet K ∧ A ⊆ K + Metric.closedBall 0 ε) :
    IsDunfordPettisSet A := by
  have hbdd : Bornology.IsBounded A := by
    obtain ⟨K, hK, hAK⟩ := h 1 one_pos
    exact (hK.isBounded.add isBounded_closedBall).subset hAK
  refine ⟨hbdd, fun f hf ε hε ↦ ?_⟩
  have hf_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.toOrderedDual (f n)) :=
    (OrderedDual.isWeakNullSeq_iff_ofOrderedDual.mpr hf).isWeakStarNullSeq
  obtain ⟨M, hM0, hM⟩ := hf_ws.exists_norm_le
  let δ : ℝ := ε / (2 * (M + 1))
  obtain ⟨K, hK, hAK⟩ := h δ (div_pos hε (by positivity))
  filter_upwards [hK.2 f hf (ε / 2) (half_pos hε)] with n hn x hx
  obtain ⟨k, hkK, w, hw, rfl⟩ := hAK hx
  have hfw : |f n w| ≤ ε / 2 :=
    (((f n).le_opNorm w).trans (mul_le_mul (hM n) (mem_closedBall_zero_iff.mp hw)
      (norm_nonneg _) hM0)).trans <| by
        dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; linarith
  exact (map_add (f n) k w ▸ abs_add_le _ _).trans (by linarith [hn k hkK])

/-- **Grothendieck's almost-limited-set approximation lemma**: if `A ⊆ E` is absorbed within every
`ε > 0` by an almost limited set in a Banach lattice, then `IsAlmostLimitedSet A`. -/
theorem isAlmostLimitedSet_of_forall_subset_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [CompleteSpace E] {A : Set E}
    (h : ∀ ε > 0, ∃ K : Set E, IsAlmostLimitedSet K ∧ A ⊆ K + Metric.closedBall 0 ε) :
    IsAlmostLimitedSet A := by
  have hbdd : Bornology.IsBounded A := by
    obtain ⟨K, hK, hAK⟩ := h 1 one_pos
    exact (hK.isBounded.add isBounded_closedBall).subset hAK
  refine ⟨hbdd, fun f hd hf ε hε ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.exists_norm_le
  let δ : ℝ := ε / (2 * (M + 1))
  obtain ⟨K, hK, hAK⟩ := h δ (div_pos hε (by positivity))
  filter_upwards [hK.2 f hd hf (ε / 2) (half_pos hε)] with n hn x hx
  obtain ⟨k, hkK, w, hw, rfl⟩ := hAK hx
  have hfw : |OrderedDual.ofOrderedDual (f n) w| ≤ ε / 2 :=
    (((OrderedDual.ofOrderedDual (f n)).le_opNorm w).trans
      (mul_le_mul (by simpa using hM n) (mem_closedBall_zero_iff.mp hw)
        (norm_nonneg _) hM0)).trans <| by
      dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; linarith
  exact (map_add (OrderedDual.ofOrderedDual (f n)) k w ▸ abs_add_le _ _).trans
    (by linarith [hn k hkK])

/-- **Grothendieck's almost-order-bounded approximation lemma**: if `A ⊆ E` is absorbed within
every `ε > 0` by an almost order bounded set, then `IsAlmostOrderBoundedSet A`. -/
theorem isAlmostOrderBoundedSet_of_forall_subset_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [Lattice E] {A : Set E}
    (h : ∀ ε > 0, ∃ K : Set E, IsAlmostOrderBoundedSet K ∧ A ⊆ K + Metric.closedBall 0 ε) :
    IsAlmostOrderBoundedSet A := by
  intro ε hε
  obtain ⟨K, hK, hAK⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨u, hu0, hKu⟩ := hK (ε / 2) (half_pos hε)
  refine ⟨u, hu0, fun x hx ↦ ?_⟩
  obtain ⟨k, hkK, w₁, hw₁, rfl⟩ := hAK hx
  obtain ⟨y, hyu, w₂, hw₂, rfl⟩ := hKu hkK
  refine ⟨y, hyu, w₂ + w₁, mem_closedBall_zero_iff.mpr ?_, (add_assoc y w₂ w₁).symm⟩
  exact (norm_add_le w₂ w₁).trans
    (by linarith [mem_closedBall_zero_iff.mp hw₁, mem_closedBall_zero_iff.mp hw₂])

/-- **Grothendieck's L-weakly-compact approximation lemma**: if `A ⊆ E` is absorbed within every
`ε > 0` by an L-weakly compact set, then `IsLWeaklyCompactSet A`. -/
theorem isLWeaklyCompactSet_of_forall_subset_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] {A : Set E}
    (h : ∀ ε > 0, ∃ K : Set E, IsLWeaklyCompactSet K ∧ A ⊆ K + Metric.closedBall 0 ε) :
    IsLWeaklyCompactSet A := by
  have hbdd : Bornology.IsBounded A := by
    obtain ⟨K, hK, hAK⟩ := h 1 one_pos
    exact (hK.isBounded.add isBounded_closedBall).subset hAK
  refine ⟨hbdd, fun d hd hdisj ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hAK⟩ := h (ε / 2) (half_pos hε)
  choose a haA hda using hd
  choose k hkK w hw hakw using fun n ↦ hAK (haA n)
  let d₁ : ℕ → E := fun n ↦ |d n| ⊓ |k n|
  have hd₁_mem (n : ℕ) : d₁ n ∈ solidHull K :=
    ⟨k n, hkK n, (abs_of_nonneg (le_inf (abs_nonneg _) (abs_nonneg _))).trans_le inf_le_right⟩
  have hd₁_disj : IsDisjointSeq d₁ := hdisj.abs.mono_abs fun n ↦ by
    rw [abs_of_nonneg (le_inf (abs_nonneg _) (abs_nonneg _)), abs_abs]; exact inf_le_left
  filter_upwards [(Metric.tendsto_nhds.mp (hK.2 d₁ hd₁_mem hd₁_disj)) (ε / 2) (half_pos hε)]
    with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  have hrem : |d n| - d₁ n ≤ |w n| := by
    dsimp [d₁]; rw [sub_inf, sub_self]
    refine sup_le (abs_nonneg _) (sub_le_iff_le_add'.mpr ((hda n).trans ?_))
    simpa only [hakw n] using abs_add_le (k n) (w n)
  have hrem_norm : ‖|d n| - d₁ n‖ ≤ ε / 2 :=
    ((norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr inf_le_left) hrem).trans_eq
      (norm_abs_eq_norm _)).trans (mem_closedBall_zero_iff.mp (hw n))
  have hdn_norm : ‖d n‖ ≤ ‖d₁ n‖ + ‖|d n| - d₁ n‖ := by
    rw [← norm_abs_eq_norm (d n)]
    simpa only [add_sub_cancel] using norm_add_le (d₁ n) (|d n| - d₁ n)
  linarith

end GrothendieckApprox

/-! ### 2. Solid Seminorm Approximation & L-Weakly Compact Sets (`thm:blo-ss-approx`) -/

section SolidSeminormApprox

private lemma exists_violating_seq_solidSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {A : Set E} {ρ : E → ℝ}
    (h_solid : ∀ ⦃x y⦄, |x| ≤ |y| → ρ x ≤ ρ y) {ε : ℝ}
    (hcontra : ∀ (r : ℕ) (x : Fin r → E), (∀ j, x j ∈ A) →
      ∃ a ∈ A, ε < ρ ((|a| - (4 : ℝ) ^ r • ∑ j : Fin r, |x j|)⁺)) (p : ℕ) :
    ∃ y : ℕ → E, (∀ k, y k ∈ A) ∧
      ∀ k, ε < ρ ((|y k| - (4 : ℝ) ^ (p + k) • ∑ j ∈ Finset.range k, |y j|)⁺) := by
  obtain ⟨a₀, ha₀A, _⟩ := hcontra 0 Fin.elim0 (fun j ↦ j.elim0)
  have hstep (k : ℕ) (f : ℕ → E) :
      ∃ a ∈ A, (∀ j < k, f j ∈ A) →
        ε < ρ ((|a| - (4 : ℝ) ^ (p + k) • ∑ j ∈ Finset.range k, |f j|)⁺) := by
    by_cases hfA : ∀ j < k, f j ∈ A
    · let g : Fin (p + k) → E := fun i ↦ if h : (i : ℕ) < k then f i else a₀
      have hgA (i : Fin (p + k)) : g i ∈ A := by
        dsimp [g]; split_ifs with h
        · exact hfA i h
        · exact ha₀A
      obtain ⟨a, haA, hgt⟩ := hcontra (p + k) g hgA
      refine ⟨a, haA, fun _ ↦ hgt.trans_le ?_⟩
      have hsum_le : (∑ j ∈ Finset.range k, |f j|) ≤ ∑ i : Fin (p + k), |g i| := by
        have hg_sum : (∑ i : Fin (p + k), |g i|) =
            ∑ j ∈ Finset.range (p + k), |if j < k then f j else a₀| :=
          Fin.sum_univ_eq_sum_range (fun j ↦ |if j < k then f j else a₀|) (p + k)
        rw [hg_sum]
        have hsub : Finset.range k ⊆ Finset.range (p + k) := Finset.range_mono (by omega)
        calc ∑ j ∈ Finset.range k, |f j|
            = ∑ j ∈ Finset.range k, |if j < k then f j else a₀| :=
              Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
          _ ≤ ∑ j ∈ Finset.range (p + k), |if j < k then f j else a₀| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      exact h_solid <| by
        rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
        exact sup_le ((sub_le_sub_left (smul_le_smul_of_nonneg_left hsum_le (by positivity))
          |a|).trans (le_posPart _)) (posPart_nonneg _)
    · exact ⟨a₀, ha₀A, fun h ↦ (hfA h).elim⟩
  choose nxt hnxt_mem hnxt_gt using hstep
  let build : ℕ → ℕ → E := Nat.rec (fun _ ↦ a₀) fun k prev n ↦
    if n = k then nxt k prev else prev n
  have hbuild_succ (m n : ℕ) :
      build (m + 1) n = if n = m then nxt m (build m) else build m n := rfl
  have hbuild_step (k : ℕ) : ∀ d : ℕ, build (k + 1 + d) k = nxt k (build k) := by
    intro d
    induction d with
    | zero => simpa using hbuild_succ k k
    | succ d ihd =>
      have hne : k ≠ k + 1 + d := by omega
      have h1 : build (k + 1 + d + 1) k = build (k + 1 + d) k := by
        rw [hbuild_succ]; simp [hne]
      simpa only [Nat.add_assoc] using h1.trans ihd
  have hbuild_prefix (r k : ℕ) (hkr : k < r) : build r k = nxt k (build k) := by
    have hr : r = k + 1 + (r - (k + 1)) := by omega
    rw [hr]
    exact hbuild_step k (r - (k + 1))
  let y : ℕ → E := fun k ↦ nxt k (build k)
  have hyA (k : ℕ) : y k ∈ A := hnxt_mem k (build k)
  refine ⟨y, hyA, fun k ↦ ?_⟩
  have hmem_k : ∀ j < k, build k j ∈ A := fun j hj ↦ by
    rw [hbuild_prefix k j hj]; exact hyA j
  have h := hnxt_gt k (build k) hmem_k
  have hsum_eq : (∑ j ∈ Finset.range k, |build k j|) = ∑ j ∈ Finset.range k, |y j| :=
    Finset.sum_congr rfl fun j hj ↦
      congrArg abs (hbuild_prefix k j (Finset.mem_range.mp hj))
  rwa [hsum_eq] at h

/-- **Aliprantis–Burkinshaw Theorem 4.36 (Solid seminorm approximation)**: if `A ⊆ E` is
norm-bounded and `ρ : E → ℝ` is a norm-bounded solid subadditive functional vanishing
along every disjoint sequence in `solidHull A`, then for every `ε > 0` there exist `r : ℕ` and
`x₁, ..., x_r ∈ A` such that `∀ a ∈ A, ρ ((|a| - 4 ^ r • ∑ j, |x_j|)⁺) ≤ ε`. -/
theorem exists_le_solidSeminorm_sub_posPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    {A : Set E} (hbdd : Bornology.IsBounded A) {ρ : E → ℝ}
    (h_add : ∀ x y, ρ (x + y) ≤ ρ x + ρ y)
    (h_solid : ∀ ⦃x y⦄, |x| ≤ |y| → ρ x ≤ ρ y)
    (h_cont : ∃ L ≥ 0, ∀ x, ρ x ≤ L * ‖x‖)
    (h_disj : ∀ d : ℕ → E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
      Tendsto (fun n ↦ ρ (d n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (x : Fin r → E), (∀ j, x j ∈ A) ∧
      ∀ a ∈ A, ρ ((|a| - (4 : ℝ) ^ r • ∑ j : Fin r, |x j|)⁺) ≤ ε := by
  by_contra! hcontra
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hnorm_A {a : E} (ha : a ∈ A) : ‖a‖ ≤ M' := (hM a ha).trans (le_max_left M 0)
  obtain ⟨L, hL0, hL⟩ := h_cont
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one
    (div_pos (by positivity : 0 < ε / 4) (by positivity : 0 < L * M' + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hp_bound : (2 : ℝ)⁻¹ ^ p * (L * M') < ε / 4 := by
    have h1 : (2 : ℝ)⁻¹ ^ p * (L * M' + 1) < ε / 4 := by
      simpa [one_div] using (lt_div_iff₀ (by positivity : 0 < L * M' + 1)).mp hp
    nlinarith [pow_pos (by positivity : (0 : ℝ) < 2⁻¹) p, mul_nonneg hL0 hM'_nonneg]
  obtain ⟨y, hyA, hy_gt⟩ := exists_violating_seq_solidSeminorm h_solid hcontra p
  have htail_summable (k : ℕ) :
      Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (p + 2 * (k + 1 + m)) • |y (k + 1 + m)|) := by
    refine Summable.of_norm_bounded
      (g := fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (p + 2 * k + 2) * M') * ((1 / 2 : ℝ) ^ m))
      ((summable_geometric_two).mul_left _) fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_abs_eq_norm, one_div]
    have hexp : p + 2 * (k + 1 + m) ≥ (p + 2 * k + 2) + m := by omega
    calc (2 : ℝ)⁻¹ ^ (p + 2 * (k + 1 + m)) * ‖y (k + 1 + m)‖
        ≤ (2 : ℝ)⁻¹ ^ ((p + 2 * k + 2) + m) * M' :=
          mul_le_mul (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp)
            (hnorm_A (hyA _)) (norm_nonneg _) (by positivity)
      _ = ((2 : ℝ)⁻¹ ^ (p + 2 * k + 2) * M') * ((2 : ℝ)⁻¹) ^ m := by rw [pow_add]; ring
  let tail : ℕ → E := fun k ↦ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (p + 2 * (k + 1 + m)) • |y (k + 1 + m)|
  have htail_nonneg (k : ℕ) : 0 ≤ tail k :=
    tsum_nonneg fun _ ↦ smul_nonneg (by positivity) (abs_nonneg _)
  have htail_norm (k : ℕ) : ‖(2 : ℝ) ^ (2 * k + 1) • tail k‖ ≤ (2 : ℝ)⁻¹ ^ p * M' * 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hdom (m : ℕ) : ‖(2 : ℝ)⁻¹ ^ (p + 2 * (k + 1 + m)) • |y (k + 1 + m)|‖ ≤
        ((2 : ℝ)⁻¹ ^ (p + 2 * k + 2) * M') * ((1 / 2 : ℝ) ^ m) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_abs_eq_norm, one_div]
      have hexp : p + 2 * (k + 1 + m) ≥ (p + 2 * k + 2) + m := by omega
      calc (2 : ℝ)⁻¹ ^ (p + 2 * (k + 1 + m)) * ‖y (k + 1 + m)‖
          ≤ (2 : ℝ)⁻¹ ^ ((p + 2 * k + 2) + m) * M' :=
            mul_le_mul (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp)
              (hnorm_A (hyA _)) (norm_nonneg _) (by positivity)
        _ = ((2 : ℝ)⁻¹ ^ (p + 2 * k + 2) * M') * ((2 : ℝ)⁻¹) ^ m := by rw [pow_add]; ring
    have hghas : HasSum (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (p + 2 * k + 2) * M') * ((1 / 2 : ℝ) ^ m))
        ((2 : ℝ)⁻¹ ^ (p + 2 * k + 1) * M') := by
      have hg := hasSum_geometric_two.mul_left ((2 : ℝ)⁻¹ ^ (p + 2 * k + 2) * M')
      rwa [show (2 : ℝ)⁻¹ ^ (p + 2 * k + 2) * M' * 2 = (2 : ℝ)⁻¹ ^ (p + 2 * k + 1) * M' by
        rw [show p + 2 * k + 2 = (p + 2 * k + 1) + 1 by omega, pow_succ]; ring] at hg
    have hle : ‖tail k‖ ≤ (2 : ℝ)⁻¹ ^ (p + 2 * k + 1) * M' := tsum_of_norm_bounded hghas hdom
    have hprod : (2 : ℝ) ^ (2 * k + 1) * ((2 : ℝ)⁻¹ ^ (p + 2 * k + 1) * M') =
        (2 : ℝ)⁻¹ ^ p * M' := by
      have hp1 : (2 : ℝ)⁻¹ ^ (p + 2 * k + 1) = (2 : ℝ)⁻¹ ^ p * ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by
        rw [inv_pow, inv_pow, show p + 2 * k + 1 = p + (2 * k + 1) by omega, pow_add, mul_inv]
      rw [hp1]
      have hne : ((2 : ℝ) ^ (2 * k + 1)) ≠ 0 := by positivity
      calc (2 : ℝ) ^ (2 * k + 1) * ((2 : ℝ)⁻¹ ^ p * ((2 : ℝ) ^ (2 * k + 1))⁻¹ * M')
          = ((2 : ℝ) ^ (2 * k + 1) * ((2 : ℝ) ^ (2 * k + 1))⁻¹) * ((2 : ℝ)⁻¹ ^ p * M') := by ring
        _ = (2 : ℝ)⁻¹ ^ p * M' := by rw [mul_inv_cancel₀ hne, one_mul]
    have h3 : (2 : ℝ) ^ (2 * k + 1) * ‖tail k‖ ≤ (2 : ℝ)⁻¹ ^ p * M' :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hprod
    nlinarith [pow_pos (by positivity : (0 : ℝ) < 2⁻¹) p, hM'_nonneg]
  let d : ℕ → E := fun k ↦ (|y k| - (4 : ℝ) ^ (p + k) • ∑ j ∈ Finset.range k, |y j| -
    (2 : ℝ) ^ (2 * k + 1) • tail k)⁺
  have hd_mem (k : ℕ) : d k ∈ solidHull A := ⟨y k, hyA k, by
    rw [abs_of_nonneg (posPart_nonneg _)]
    exact sup_le ((sub_le_self _ (smul_nonneg (by positivity) (htail_nonneg k))).trans
      (sub_le_self _ (smul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))) (abs_nonneg _)⟩
  have hd_disj : IsDisjointSeq d := by
    suffices hlt : ∀ {k s : ℕ}, k < s → d k ⊓ d s = 0 by
      intro k s hks; rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
      rcases lt_trichotomy k s with h | rfl | h
      · exact hlt h
      · exact (hks rfl).elim
      · rw [inf_comm]; exact hlt h
    intro k s hks
    let m := s - (k + 1)
    have htail_ge : (2 : ℝ)⁻¹ ^ (p + 2 * s) • |y s| ≤ tail k := by
      have hterm := Summable.le_tsum (htail_summable k) m
        (fun _ _ ↦ smul_nonneg (by positivity) (abs_nonneg _))
      rwa [show k + 1 + m = s by omega] at hterm
    let C : ℝ := (2 : ℝ) ^ (p + 2 * s - (2 * k + 1))
    have hC_pos : 0 < C := by positivity
    have hcoeff : (2 : ℝ) ^ (2 * k + 1) * (2 : ℝ)⁻¹ ^ (p + 2 * s) = C⁻¹ := by
      have hsplit : (2 : ℝ) ^ (p + 2 * s) = (2 : ℝ) ^ (2 * k + 1) * C := by
        dsimp [C]
        rw [← pow_add, show (2 * k + 1) + (p + 2 * s - (2 * k + 1)) = p + 2 * s by omega]
      rw [inv_pow, hsplit, mul_inv,
        mul_inv_cancel_left₀ (by positivity : ((2 : ℝ) ^ (2 * k + 1)) ≠ 0)]
    have hdk_le : d k ≤ C⁻¹ • (C • |y k| - |y s|)⁺ := by
      have h2_ge : C⁻¹ • |y s| ≤ (2 : ℝ) ^ (2 * k + 1) • tail k := by
        have hstep :=
          smul_le_smul_of_nonneg_left htail_ge (by positivity : (0 : ℝ) ≤ 2 ^ (2 * k + 1))
        rwa [smul_smul, hcoeff] at hstep
      have h1 : |y k| - (4 : ℝ) ^ (p + k) • ∑ j ∈ Finset.range k, |y j| -
          (2 : ℝ) ^ (2 * k + 1) • tail k ≤ |y k| - C⁻¹ • |y s| :=
        (sub_le_sub_left h2_ge _).trans
          (sub_le_sub_right (sub_le_self _ (smul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) _)
      have h2 : |y k| - C⁻¹ • |y s| = C⁻¹ • (C • |y k| - |y s|) := by
        rw [smul_sub, inv_smul_smul₀ hC_pos.ne']
      exact sup_le ((h1.trans_eq h2).trans (smul_le_smul_of_nonneg_left (le_posPart _)
        (inv_nonneg.mpr hC_pos.le))) (smul_nonneg (inv_nonneg.mpr hC_pos.le) (posPart_nonneg _))
    have hC_le_4ps : C ≤ (4 : ℝ) ^ (p + s) := by
      dsimp [C]
      rw [show (4 : ℝ) ^ (p + s) = (2 : ℝ) ^ (2 * (p + s)) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum_ge : C • |y k| ≤ (4 : ℝ) ^ (p + s) • ∑ j ∈ Finset.range s, |y j| :=
      (smul_le_smul_of_nonneg_right hC_le_4ps (abs_nonneg _)).trans
        (smul_le_smul_of_nonneg_left
          (Finset.single_le_sum (f := fun j ↦ |y j|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.mpr hks)) (by positivity))
    have hds_le : d s ≤ (|y s| - C • |y k|)⁺ :=
      sup_le ((sub_le_self _ (smul_nonneg (by positivity) (htail_nonneg s))).trans
        ((sub_le_sub_left hsum_ge _).trans (le_posPart _))) (posPart_nonneg _)
    let K_max := max C⁻¹ 1
    have hK_pos : 0 < K_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have horth : (C⁻¹ • (C • |y k| - |y s|)⁺) ⊓ (|y s| - C • |y k|)⁺ = 0 := by
      have hmap := ((OrderIso.smulRight (β := E) hK_pos).map_inf
        (C • |y k| - |y s|)⁺ (|y s| - C • |y k|)⁺).symm
      have hle2 : (|y s| - C • |y k|)⁺ ≤ K_max • (|y s| - C • |y k|)⁺ := by
        simpa only [one_smul] using
          smul_le_smul_of_nonneg_right (le_max_right C⁻¹ 1) (posPart_nonneg (|y s| - C • |y k|))
      refine le_antisymm ?_
        (le_inf (smul_nonneg (inv_nonneg.mpr hC_pos.le) (posPart_nonneg _)) (posPart_nonneg _))
      calc (C⁻¹ • (C • |y k| - |y s|)⁺) ⊓ (|y s| - C • |y k|)⁺
          ≤ (K_max • (C • |y k| - |y s|)⁺) ⊓ (K_max • (|y s| - C • |y k|)⁺) :=
            inf_le_inf (smul_le_smul_of_nonneg_right (le_max_left C⁻¹ 1) (posPart_nonneg _)) hle2
        _ = K_max • ((C • |y k| - |y s|)⁺ ⊓ (C • |y k| - |y s|)⁻) := by
            simpa only [OrderIso.smulRight_apply,
              show |y s| - C • |y k| = -(C • |y k| - |y s|) by abel, posPart_neg] using hmap
        _ = 0 := by rw [posPart_inf_negPart_eq_zero, smul_zero]
    exact le_antisymm ((inf_le_inf hdk_le hds_le).trans_eq horth)
      (le_inf (posPart_nonneg _) (posPart_nonneg _))
  have hd_big (k : ℕ) : ε / 2 ≤ ρ (d k) := by
    let w_k := (|y k| - (4 : ℝ) ^ (p + k) • ∑ j ∈ Finset.range k, |y j|)⁺
    let t_k := (2 : ℝ) ^ (2 * k + 1) • tail k
    have htk0 : 0 ≤ t_k := smul_nonneg (by positivity) (htail_nonneg k)
    have hwk_le : w_k ≤ d k + t_k :=
      sup_le (sub_le_iff_le_add.mp (le_posPart _)) (add_nonneg (posPart_nonneg _) htk0)
    have hρ_wk : ρ w_k ≤ ρ (d k) + ρ t_k :=
      (h_solid (by rw [abs_of_nonneg (posPart_nonneg _),
        abs_of_nonneg (add_nonneg (posPart_nonneg _) htk0)]; exact hwk_le)).trans (h_add _ _)
    have hρ_tk : ρ t_k ≤ ε / 2 := calc
      ρ t_k ≤ L * ‖t_k‖ := hL t_k
      _ ≤ L * ((2 : ℝ)⁻¹ ^ p * M' * 2) := mul_le_mul_of_nonneg_left (htail_norm k) hL0
      _ = 2 * ((2 : ℝ)⁻¹ ^ p * (L * M')) := by ring
      _ ≤ 2 * (ε / 4) := by linarith
      _ = ε / 2 := by ring
    linarith [hy_gt k]
  exact not_le_of_gt (half_pos hε) (ge_of_tendsto' (h_disj d hd_mem hd_disj) hd_big)

section LWeaklyCompactEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]

/-- **Characterization of L-weakly compact sets via approximation in $E^a$**
(Meyer-Nieberg Prop. 3.6.2 / Aliprantis–Burkinshaw Thm. 4.36): `A ⊆ E` is L-weakly compact if and
only if for every `ε > 0` there exists `0 ≤ u ∈ orderContinuousPart E` with
`A ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε`. -/
theorem isLWeaklyCompactSet_iff_approx_orderContinuousPart {A : Set E} :
    IsLWeaklyCompactSet A ↔
      ∀ ε > 0, ∃ u ∈ orderContinuousPart E, 0 ≤ u ∧ A ⊆ Set.Icc (-u) u + Metric.closedBall 0 ε := by
  constructor
  · intro hA ε hε
    obtain ⟨r, x, hxA, happrox⟩ := exists_le_solidSeminorm_sub_posPart hA.isBounded norm_add_le
      (fun _ _ h ↦ HasSolidNorm.solid h) ⟨1, zero_le_one, fun z ↦ by simp⟩ hA.2 hε
    let u : E := (4 : ℝ) ^ r • ∑ j : Fin r, |x j|
    have hu0 : 0 ≤ u := smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hu_mem : u ∈ orderContinuousPart E :=
      (orderContinuousPart E).smul_mem _ <| (orderContinuousPart E).sum_mem fun j _ ↦
        abs_mem_orderContinuousPart_iff.mpr (hA.subset_orderContinuousPart (hxA j))
    exact ⟨u, hu_mem, hu0, (subset_Icc_add_closedBall_iff hu0 ε).mpr happrox⟩
  · intro h
    refine isLWeaklyCompactSet_of_forall_subset_add_closedBall fun ε hε ↦ ?_
    obtain ⟨u, hu_mem, hu0, hAu⟩ := h ε hε
    refine ⟨Set.Icc (-u) u, ?_, hAu⟩
    have hsub : Set.Icc (-u) u ⊆ solidHull (Set.Icc 0 |u|) := fun y hy ↦
      ⟨|u|, ⟨abs_nonneg u, le_rfl⟩, (sup_le hy.2 (neg_le.mp hy.1)).trans
        ((le_abs_self u).trans_eq (abs_abs u).symm)⟩
    exact ((isLWeaklyCompactSet_solidHull_iff.mpr
      (mem_orderContinuousPart_iff_isLWeaklyCompactSet_Icc.mp hu_mem))).subset hsub

/-- Every L-weakly compact subset of a Banach lattice is almost order bounded. -/
theorem IsLWeaklyCompactSet.isAlmostOrderBoundedSet {A : Set E} (hA : IsLWeaklyCompactSet A) :
    IsAlmostOrderBoundedSet A := fun ε hε ↦ by
  obtain ⟨u, _, hu0, hAu⟩ := isLWeaklyCompactSet_iff_approx_orderContinuousPart.mp hA ε hε
  exact ⟨u, hu0, hAu⟩

/-- In a Banach lattice with order-continuous norm, L-weakly compact sets and almost order bounded
sets coincide. -/
theorem isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet [HasOrderContinuousNorm E] {A : Set E} :
    IsLWeaklyCompactSet A ↔ IsAlmostOrderBoundedSet A := by
  refine ⟨IsLWeaklyCompactSet.isAlmostOrderBoundedSet, fun h ↦ ?_⟩
  rw [isLWeaklyCompactSet_iff_approx_orderContinuousPart]
  intro ε hε
  obtain ⟨u, hu0, hAu⟩ := h ε hε
  have htop : orderContinuousPart E = ⊤ := orderContinuousPart_eq_top_iff.mpr inferInstance
  exact ⟨u, htop ▸ Submodule.mem_top, hu0, hAu⟩

/-- Every L-weakly compact subset of a real Banach lattice is relatively weakly compact
(`IsCompact (closure (toWeakSpace ℝ E '' A))`). -/
theorem IsLWeaklyCompactSet.isCompact_closure_toWeakSpace {A : Set E}
    (hA : IsLWeaklyCompactSet A) : IsCompact (closure (toWeakSpace ℝ E '' A)) := by
  refine isCompact_closure_toWeakSpace_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, hu_mem, _, hAu⟩ := isLWeaklyCompactSet_iff_approx_orderContinuousPart.mp hA ε hε
  refine ⟨Set.Icc (-u) u, ?_, hAu⟩
  let u' : orderContinuousPart E := ⟨u, hu_mem⟩
  have hK' : IsCompact (toWeakSpace ℝ (orderContinuousPart E) '' Set.Icc (-u') u') :=
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm (-u') u'
  let ι : orderContinuousPart E →L[ℝ] E := (orderContinuousPart E).subtypeL
  have himg : toWeakSpace ℝ E '' Set.Icc (-u) u =
      WeakSpace.map ι '' (toWeakSpace ℝ (orderContinuousPart E) '' Set.Icc (-u') u') := by
    ext w; simp only [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_mem : y ∈ orderContinuousPart E :=
        orderContinuousPart_solid hu_mem
          ((sup_le hy.2 (neg_le.mp hy.1)).trans (le_abs_self u))
      exact ⟨toWeakSpace ℝ (orderContinuousPart E) ⟨y, hy_mem⟩, ⟨⟨y, hy_mem⟩, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨y, _⟩, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [himg, (hK'.image (WeakSpace.map ι).continuous).isClosed.closure_eq]
  exact hK'.image (WeakSpace.map ι).continuous

end LWeaklyCompactEquiv

end SolidSeminormApprox

end BanachLattice

end
