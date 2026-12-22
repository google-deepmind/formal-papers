module

public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Dynamics.SoficMeanDimension.Defs

import Mathlib.Algebra.BigOperators.Field

/-!
# Multiscale Sofic Quasitiling and Approximate Orbit Bridges

This module formalizes the Elek–Szabó and Kerr–Li multiscale greedy quasitiling of a finite
permutation model $\sigma : G \to \mathrm{Sym}(d)$ by nested Følner shapes $E_0, \dots, E_{k-1}
\subseteq G$, establishes asymptotic full density of the good center set `Dynamics.soficGoodSet`
along any sequential sofic approximation and existence of nested `(K, θ)`-invariant Følner towers,
and proves the forward block-encoding $\ell^2$-equivariance and backward Markov bad-coordinate
counting bridges connecting $X^m$ with the approximate orbit space `Dynamics.soficMapSet`.

## Main declarations

- `Dynamics.soficGoodSet`, `Dynamics.mem_soficGoodSet_iff`,
  `Dynamics.tendsto_card_sdiff_soficGoodSet_div`, `Group.exists_nested_isFolnerInvariant`:
  the good center finset $\Omega_{\mathrm{good}}(E, F, \sigma) \subseteq \mathrm{Fin}\,d$,
  vanishing of the normalized bad-center fraction along sequential sofic approximations, and
  existence of nested `(K, θ)`-invariant Følner towers.
- `Dynamics.IsSoficQuasitiling`, `Dynamics.exists_isSoficQuasitiling`:
  multiscale $(E, F, \delta)$-quasitilings of `Fin d` under `σ` and the Elek–Szabó / Kerr–Li
  multiscale greedy quasitiling theorem with explicit uncovered-vertex upper bound.
- `Dynamics.IsSoficQuasitiling.blockEncode`,
  `Dynamics.IsSoficQuasitiling.continuous_blockEncode`,
  `Dynamics.IsSoficQuasitiling.le_prodDistInfty_blockEncode`,
  `Dynamics.IsSoficQuasitiling.prodDistL2_blockEncode_le`,
  `Dynamics.IsSoficQuasitiling.blockEncode_mem_soficMapSet`:
  the block-encoding map $\Phi_{\mathcal{Q}, x_0} : (\mathrm{Fin}\,m \to X) \to (\mathrm{Fin}\,d
  \to X)$, continuity, $\ell^\infty$ coordinate expansion, and forward $\ell^2$-equivariance.
- `Dynamics.IsSoficQuasitiling.badCoordFinset`,
  `Dynamics.IsSoficQuasitiling.card_badCoordFinset_le`:
  bad tile coordinates and the Markov bad-coordinate bound on `Dynamics.soficMapSet`.

## References

* Lei Jin, Yixiao Qiao, *Mean dimension of product spaces: a fundamental formula*,
  arXiv:2102.10358 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators Pointwise symmDiff Topology

/-! ### 1. Good sofic centers and nested Følner preparation -/

namespace Dynamics

section SoficGoodSet

/-- The good center finset $\Omega_{\mathrm{good}}(E, F, \sigma) \subseteq \mathrm{Fin}\,d$ where
$s \mapsto \sigma(s)(c)$ is injective on each $E_r$, $\sigma(e_1)^{-1}(\sigma(e_2)(c)) =
\sigma(e_1^{-1} e_2)(c)$ for $j < r$, $e_1 \in E_j$, $e_2 \in E_r$, and
$\sigma(f)(\sigma(s)(c)) = \sigma(f s)(c)$ for $f \in F$, $s \in E_r$. -/
noncomputable def soficGoodSet {G : Type*} [Group G] {k : ℕ} (E : Fin k → Finset G)
    (F : Finset G) {d : ℕ} (σ : G → Equiv.Perm (Fin d)) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun c : Fin d ↦
    (∀ r : Fin k, Set.InjOn (fun s : G ↦ σ s c) (E r : Set G)) ∧
      (∀ r j : Fin k, j < r → ∀ e₁ ∈ E j, ∀ e₂ ∈ E r,
        (σ e₁)⁻¹ (σ e₂ c) = σ (e₁⁻¹ * e₂) c) ∧
      (∀ r : Fin k, ∀ f ∈ F, ∀ s ∈ E r, σ f (σ s c) = σ (f * s) c)

theorem soficGoodSet_def {G : Type*} [Group G] {k : ℕ} (E : Fin k → Finset G)
    (F : Finset G) {d : ℕ} (σ : G → Equiv.Perm (Fin d)) :
    soficGoodSet E F σ = by
      classical
      exact Finset.univ.filter fun c : Fin d ↦
        (∀ r : Fin k, Set.InjOn (fun s : G ↦ σ s c) (E r : Set G)) ∧
          (∀ r j : Fin k, j < r → ∀ e₁ ∈ E j, ∀ e₂ ∈ E r,
            (σ e₁)⁻¹ (σ e₂ c) = σ (e₁⁻¹ * e₂) c) ∧
          (∀ r : Fin k, ∀ f ∈ F, ∀ s ∈ E r, σ f (σ s c) = σ (f * s) c) := rfl

@[simp, grind =]
theorem mem_soficGoodSet_iff {G : Type*} [Group G] {k : ℕ} {E : Fin k → Finset G}
    {F : Finset G} {d : ℕ} {σ : G → Equiv.Perm (Fin d)} {c : Fin d} :
    c ∈ soficGoodSet E F σ ↔
      (∀ r : Fin k, Set.InjOn (fun s : G ↦ σ s c) (E r : Set G)) ∧
        (∀ r j : Fin k, j < r → ∀ e₁ ∈ E j, ∀ e₂ ∈ E r,
          (σ e₁)⁻¹ (σ e₂ c) = σ (e₁⁻¹ * e₂) c) ∧
        (∀ r : Fin k, ∀ f ∈ F, ∀ s ∈ E r, σ f (σ s c) = σ (f * s) c) := by
  classical simp [soficGoodSet_def]

private lemma tendsto_sum_zero {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ x ∈ S, Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ x ∈ S, f x n) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Along any sequential sofic approximation `(d, σ)`, the normalized fraction of bad centers
`#(univ \ soficGoodSet E F (σ n)) / d n` converges to `0` as `n → ∞`. -/
theorem tendsto_card_sdiff_soficGoodSet_div {G : Type*} [Group G] {k : ℕ}
    (E : Fin k → Finset G) (F : Finset G) {d : ℕ → ℕ}
    {σ : ∀ n, G → Equiv.Perm (Fin (d n))} (hσ : Group.IsSoficApproxSeq d σ) :
    Tendsto (fun n ↦ (((Finset.univ \ soficGoodSet E F (σ n)).card : ℕ) : ℝ) / (d n : ℝ))
      atTop (𝓝 0) := by
  classical
  let P₁ : Finset (Fin k × (G × G)) :=
    Finset.univ.biUnion fun r ↦ (E r).offDiag.map ⟨fun p ↦ (r, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let P₂ : Finset ((Fin k × Fin k) × (G × G)) :=
    ((Finset.univ ×ˢ Finset.univ).filter fun q : Fin k × Fin k ↦ q.2 < q.1).biUnion fun q ↦
      (E q.2 ×ˢ E q.1).map ⟨fun p ↦ (q, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let P₃ : Finset (Fin k × (G × G)) :=
    Finset.univ.biUnion fun r ↦ (F ×ˢ E r).map ⟨fun p ↦ (r, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : ∀ n, Finset.univ \ soficGoodSet E F (σ n) ⊆
      (P₁.biUnion fun x ↦ Finset.univ.filter fun c ↦ σ n x.2.1 c = σ n x.2.2 c) ∪
      (P₂.biUnion fun x ↦ Finset.univ.filter fun c ↦
        σ n (x.2.1 * (x.2.1⁻¹ * x.2.2)) c ≠ (σ n x.2.1 * σ n (x.2.1⁻¹ * x.2.2)) c) ∪
      (P₃.biUnion fun x ↦ Finset.univ.filter fun c ↦
        σ n (x.2.1 * x.2.2) c ≠ (σ n x.2.1 * σ n x.2.2) c) := fun n c hc ↦ by
    have hnot : c ∉ soficGoodSet E F (σ n) := (Finset.mem_sdiff.mp hc).2
    rw [mem_soficGoodSet_iff] at hnot
    by_contra hall; simp only [Finset.mem_union, not_or] at hall
    rcases hall with ⟨⟨h1, h2⟩, h3⟩
    refine hnot ⟨fun r s hs t ht heq ↦ ?_, fun r j hjr e₁ he₁ e₂ he₂ ↦ ?_,
      fun r f hf s hs ↦ ?_⟩
    · by_contra hne
      exact h1 (Finset.mem_biUnion.mpr ⟨(r, (s, t)),
        Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_map.mpr ⟨(s, t), Finset.mem_offDiag.mpr ⟨hs, ht, hne⟩, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq⟩⟩)
    · have hmem : ((r, j), (e₁, e₂)) ∈ P₂ := Finset.mem_biUnion.mpr
        ⟨(r, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, hjr⟩, Finset.mem_map.mpr ⟨(e₁, e₂),
          Finset.mem_product.mpr ⟨he₁, he₂⟩, rfl⟩⟩
      have hgood : σ n (e₁ * (e₁⁻¹ * e₂)) c = (σ n e₁ * σ n (e₁⁻¹ * e₂)) c := by
        by_contra hbad
        exact h2 (Finset.mem_biUnion.mpr ⟨((r, j), (e₁, e₂)), hmem,
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbad⟩⟩)
      rw [mul_inv_cancel_left] at hgood
      exact (Equiv.symm_apply_eq (σ n e₁)).mpr hgood
    · have hmem : (r, (f, s)) ∈ P₃ := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_map.mpr ⟨(f, s), Finset.mem_product.mpr ⟨hf, hs⟩, rfl⟩⟩
      have hgood : σ n (f * s) c = (σ n f * σ n s) c := by
        by_contra hbad
        exact h3 (Finset.mem_biUnion.mpr ⟨(r, (f, s)), hmem,
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbad⟩⟩)
      exact hgood.symm
  have hlim₁ : Tendsto (fun n ↦ ∑ x ∈ P₁, (1 - (σ n x.2.1).normHammingDist (σ n x.2.2)))
      atTop (𝓝 0) := tendsto_sum_zero P₁ fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨_, _, hmap⟩
    rcases Finset.mem_map.mp hmap with ⟨p, hp, heq⟩
    have hne : x.2.1 ≠ x.2.2 := by rw [← heq]; exact (Finset.mem_offDiag.mp hp).2.2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hσ.tendsto_normHammingDist_ne hne)
  have hlim₂ : Tendsto (fun n ↦ ∑ x ∈ P₂,
      (σ n (x.2.1 * (x.2.1⁻¹ * x.2.2))).normHammingDist (σ n x.2.1 * σ n (x.2.1⁻¹ * x.2.2)))
      atTop (𝓝 0) := tendsto_sum_zero P₂ fun x _ ↦
    hσ.tendsto_normHammingDist_mul x.2.1 (x.2.1⁻¹ * x.2.2)
  have hlim₃ : Tendsto (fun n ↦ ∑ x ∈ P₃,
      (σ n (x.2.1 * x.2.2)).normHammingDist (σ n x.2.1 * σ n x.2.2)) atTop (𝓝 0) :=
    tendsto_sum_zero P₃ fun x _ ↦ hσ.tendsto_normHammingDist_mul x.2.1 x.2.2
  have hlim : Tendsto (fun n ↦
      (∑ x ∈ P₁, (1 - (σ n x.2.1).normHammingDist (σ n x.2.2))) +
      (∑ x ∈ P₂, (σ n (x.2.1 * (x.2.1⁻¹ * x.2.2))).normHammingDist
        (σ n x.2.1 * σ n (x.2.1⁻¹ * x.2.2))) +
      (∑ x ∈ P₃, (σ n (x.2.1 * x.2.2)).normHammingDist (σ n x.2.1 * σ n x.2.2)))
      atTop (𝓝 0) := by
    have h0 := (hlim₁.add hlim₂).add hlim₃
    rwa [add_zero, add_zero] at h0
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hlim
  have hdn_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hσ.pos n)
  have hcard_le : (Finset.univ \ soficGoodSet E F (σ n)).card ≤
      (∑ x ∈ P₁, (Finset.univ.filter fun c ↦ σ n x.2.1 c = σ n x.2.2 c).card) +
      (∑ x ∈ P₂, (Finset.univ.filter fun c ↦
        σ n (x.2.1 * (x.2.1⁻¹ * x.2.2)) c ≠ (σ n x.2.1 * σ n (x.2.1⁻¹ * x.2.2)) c).card) +
      (∑ x ∈ P₃, (Finset.univ.filter fun c ↦
        σ n (x.2.1 * x.2.2) c ≠ (σ n x.2.1 * σ n x.2.2) c).card) :=
    (Finset.card_le_card (hsub n)).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
        (Nat.add_le_add (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
          Finset.card_biUnion_le)))
  have hdiv : (((Finset.univ \ soficGoodSet E F (σ n)).card : ℕ) : ℝ) / (d n : ℝ) ≤
      (∑ x ∈ P₁, (((Finset.univ.filter fun c ↦ σ n x.2.1 c = σ n x.2.2 c).card : ℕ) : ℝ) /
        (d n : ℝ)) +
      (∑ x ∈ P₂, (((Finset.univ.filter fun c ↦
        σ n (x.2.1 * (x.2.1⁻¹ * x.2.2)) c ≠ (σ n x.2.1 * σ n (x.2.1⁻¹ * x.2.2)) c).card : ℕ) :
        ℝ) / (d n : ℝ)) +
      (∑ x ∈ P₃, (((Finset.univ.filter fun c ↦
        σ n (x.2.1 * x.2.2) c ≠ (σ n x.2.1 * σ n x.2.2) c).card : ℕ) : ℝ) / (d n : ℝ)) := by
    rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hdn_pos.le
  refine hdiv.trans_eq ?_
  have h1 : ∑ x ∈ P₁, (((Finset.univ.filter fun c ↦ σ n x.2.1 c = σ n x.2.2 c).card : ℕ) : ℝ) /
      (d n : ℝ) = ∑ x ∈ P₁, (1 - (σ n x.2.1).normHammingDist (σ n x.2.2)) :=
    Finset.sum_congr rfl fun x _ ↦ by
      have hpart : ((Finset.univ.filter fun c ↦ σ n x.2.1 c = σ n x.2.2 c).card : ℝ) +
          ((Finset.univ.filter fun c ↦ σ n x.2.1 c ≠ σ n x.2.2 c).card : ℝ) = (d n : ℝ) := by
        have h := Finset.card_filter_add_card_filter_not
          (fun c : Fin (d n) ↦ σ n x.2.1 c = σ n x.2.2 c) (s := Finset.univ)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]
      field_simp [hdn_pos.ne']; linarith
  have h2 : ∑ x ∈ P₂, (((Finset.univ.filter fun c ↦
      σ n (x.2.1 * (x.2.1⁻¹ * x.2.2)) c ≠ (σ n x.2.1 * σ n (x.2.1⁻¹ * x.2.2)) c).card : ℕ) :
      ℝ) / (d n : ℝ) = ∑ x ∈ P₂,
      (σ n (x.2.1 * (x.2.1⁻¹ * x.2.2))).normHammingDist (σ n x.2.1 * σ n (x.2.1⁻¹ * x.2.2)) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]
  have h3 : ∑ x ∈ P₃, (((Finset.univ.filter fun c ↦
      σ n (x.2.1 * x.2.2) c ≠ (σ n x.2.1 * σ n x.2.2) c).card : ℕ) : ℝ) / (d n : ℝ) =
      ∑ x ∈ P₃, (σ n (x.2.1 * x.2.2)).normHammingDist (σ n x.2.1 * σ n x.2.2) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]
  rw [h1, h2, h3]

end SoficGoodSet

end Dynamics

namespace Group

/-- **Nested Følner tower preparation**: in any group `G` admitting Følner sets, for every finite
`K, F : Finset G`, tolerances `θ > 0` and `η > 0`, and length `k : ℕ`, there exist
`(K, θ)`-invariant finite subsets `E : Fin k → Finset G` satisfying `#((f • E r) \ E r) ≤
θ * #(E r)` for `f ∈ F` and `#(((E j)⁻¹ * E r) \ E r) ≤ η * #(E r)` for `j < r`. -/
theorem exists_nested_isFolnerInvariant {G : Type*} [Group G] [DecidableEq G]
    (hG : TauCeti.HasFoelnerSets G) (K F : Finset G) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∀ k : ℕ, ∃ E : Fin k → Finset G,
      (∀ r, Group.IsFolnerInvariant K θ (E r)) ∧
      (∀ r, ∀ f ∈ F, (((f • E r) \ E r).card : ℝ) ≤ θ * ((E r).card : ℝ)) ∧
      (∀ r j : Fin k, j < r → ((((E j)⁻¹ * E r) \ E r).card : ℝ) ≤ η * ((E r).card : ℝ)) := by
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | succ k ih =>
    obtain ⟨E₀, hE₀_inv, hE₀_F, hE₀_nest⟩ := ih
    let K₁ : Finset G := insert 1 K
    let L : Finset G := K₁⁻¹ ∪ F ∪ Finset.univ.biUnion fun j : Fin k ↦ (E₀ j)⁻¹
    let N : ℝ := (L.card : ℝ) + (K₁.card : ℝ) + 1
    have hN_one : 1 ≤ N := by
      dsimp [N]
      linarith [Nat.cast_nonneg (α := ℝ) L.card, Nat.cast_nonneg (α := ℝ) K₁.card]
    have hN_pos : 0 < N := zero_lt_one.trans_le hN_one
    obtain ⟨S, hSne, hS⟩ := (TauCeti.hasFoelnerSets_iff.mp hG) L (min θ η / N) (by positivity)
    have hS_sdiff : ∀ g ∈ L, (((g • S) \ S).card : ℝ) < (min θ η / N) * (S.card : ℝ) :=
      fun g hg ↦ (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
        Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))).trans_lt (hS g hg)
    have hS_inv : Group.IsFolnerInvariant K θ S := by
      refine Group.IsFolnerInvariant.of_subset (Finset.subset_insert 1 K) ?_
      rw [Group.isFolnerInvariant_iff_card_inf']
      refine ⟨hSne, fun hK₁ne ↦ ?_⟩
      let I : Finset G := K₁.inf' hK₁ne fun g ↦ g • S
      have hI_sub : I ⊆ S := fun x hx ↦ by
        rw [Finset.mem_inf'] at hx
        simpa using hx 1 (Finset.mem_insert_self 1 K)
      have hsub_sdiff : S \ I ⊆ K₁.biUnion fun g ↦ S \ (g • S) := fun x hx ↦ by
        rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxI⟩
        rw [Finset.mem_inf'] at hxI; push Not at hxI
        rcases hxI with ⟨g, hg, hxg⟩
        exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_sdiff.mpr ⟨hxS, hxg⟩⟩
      have hcard_g : ∀ g ∈ K₁, (S \ (g • S)).card = ((g⁻¹ • S) \ S).card := fun g _ ↦ by
        refine Finset.card_bij (fun x _ ↦ g⁻¹ * x) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ mul_left_cancel h) (fun y hy ↦ ⟨g * y, ?_, inv_mul_cancel_left g y⟩)
        · rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxg⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_smul_finset.mpr ⟨x, hxS, rfl⟩,
            fun hyS ↦ hxg (Finset.mem_smul_finset.mpr ⟨g⁻¹ * x, hyS, mul_inv_cancel_left g x⟩)⟩
        · rcases Finset.mem_sdiff.mp hy with ⟨hyg, hyS⟩
          rcases Finset.mem_smul_finset.mp hyg with ⟨z, hzS, hzy⟩
          have hgz : g * y = z := by rw [← hzy, smul_eq_mul, mul_inv_cancel_left]
          exact Finset.mem_sdiff.mpr ⟨hgz ▸ hzS, fun hmem ↦ hyS (by
            rcases Finset.mem_smul_finset.mp hmem with ⟨w, hwS, hgw⟩
            exact mul_left_cancel hgw ▸ hwS)⟩
      have hsum_le : ((S \ I).card : ℝ) ≤ (K₁.card : ℝ) * ((min θ η / N) * (S.card : ℝ)) := by
        calc ((S \ I).card : ℝ)
            ≤ ∑ g ∈ K₁, (((g⁻¹ • S) \ S).card : ℝ) := by
              have h1 := (Finset.card_le_card hsub_sdiff).trans Finset.card_biUnion_le
              refine (Nat.cast_le.mpr h1).trans_eq ?_
              rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun g hg ↦ by rw [hcard_g g hg]
          _ ≤ ∑ _g ∈ K₁, (min θ η / N) * (S.card : ℝ) := Finset.sum_le_sum fun g hg ↦
              (hS_sdiff g⁻¹ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.inv_mem_inv hg)))).le
          _ = (K₁.card : ℝ) * ((min θ η / N) * (S.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hK₁_lt : (K₁.card : ℝ) * (min θ η / N) < θ := by
        rw [← mul_div_assoc, div_lt_iff₀ hN_pos]
        have hmin : min θ η ≤ θ := min_le_left θ η
        have hKN : (K₁.card : ℝ) < N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) L.card]
        nlinarith
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have hstrict : ((S \ I).card : ℝ) < θ * (S.card : ℝ) :=
        hsum_le.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hK₁_lt hS_pos)
      have hsplit : ((S \ I).card : ℝ) + (I.card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hI_sub
      linarith
    have hS_F : ∀ f ∈ F, (((f • S) \ S).card : ℝ) ≤ θ * (S.card : ℝ) := fun f hf ↦
      (hS_sdiff f (Finset.mem_union_left _ (Finset.mem_union_right _ hf))).le.trans
        (mul_le_mul_of_nonneg_right ((div_le_self (by positivity) hN_one).trans
          (min_le_left θ η)) (Nat.cast_nonneg _))
    have hS_nest : ∀ j : Fin k, ((((E₀ j)⁻¹ * S) \ S).card : ℝ) ≤ η * (S.card : ℝ) := fun j ↦ by
      have hsub_j : ((E₀ j)⁻¹ * S) \ S ⊆ (E₀ j)⁻¹.biUnion fun g ↦ (g • S) \ S := fun x hx ↦ by
        rcases Finset.mem_sdiff.mp hx with ⟨hxm, hxS⟩
        rcases Finset.mem_mul.mp hxm with ⟨g, hg, s, hs, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨g, hg,
          Finset.mem_sdiff.mpr ⟨Finset.mem_smul_finset.mpr ⟨s, hs, rfl⟩, hxS⟩⟩
      have hcard_le : ((((E₀ j)⁻¹ * S) \ S).card : ℝ) ≤
          ∑ g ∈ (E₀ j)⁻¹, (((g • S) \ S).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_j).trans Finset.card_biUnion_le
      have hsum_le : ∑ g ∈ (E₀ j)⁻¹, (((g • S) \ S).card : ℝ) ≤
          (((E₀ j)⁻¹.card : ℝ) * (min θ η / N)) * (S.card : ℝ) :=
        (Finset.sum_le_sum fun g hg ↦ (hS_sdiff g (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hg⟩))).le).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      have hcoeff : ((E₀ j)⁻¹.card : ℝ) * (min θ η / N) ≤ η := by
        rw [← mul_div_assoc, div_le_iff₀ hN_pos]
        have hsubL : (E₀ j)⁻¹ ⊆ L := fun g hg ↦
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hg⟩)
        have hc : ((E₀ j)⁻¹.card : ℝ) ≤ (L.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsubL)
        have hleL : ((E₀ j)⁻¹.card : ℝ) ≤ N := by
          dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) K₁.card]
        nlinarith [min_le_right θ η]
      exact hcard_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)))
    refine ⟨Fin.snoc E₀ S, ?_, ?_, ?_⟩
    · intro r; refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · simpa using hS_inv
      · simpa using hE₀_inv j
    · intro r; refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · simpa using hS_F
      · simpa using hE₀_F j
    · intro r j hjr
      refine Fin.lastCases (fun hlt ↦ ?_) (fun i hlt ↦ ?_) r hjr
      · let j' : Fin k := ⟨j.val, hlt⟩
        have hj_eq : j = j'.castSucc := rfl
        rw [hj_eq, Fin.snoc_last, Fin.snoc_castSucc]; exact hS_nest j'
      · have hj_lt : j.val < i.val := hlt
        let j' : Fin k := ⟨j.val, hj_lt.trans i.isLt⟩
        have hj_eq : j = j'.castSucc := rfl
        rw [hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hE₀_nest i j' hj_lt

end Group

/-! ### 2. Multiscale greedy sofic quasitiling -/

namespace Dynamics

section MultiscaleQuasitiling

/-- Predicate asserting that `(idx, c, D')` (with `m` tiles) is a multiscale
$(E, F, \delta)$-quasitiling of `Fin d` under `σ : G → Equiv.Perm (Fin d)`. -/
def IsSoficQuasitiling {G : Type*} [Group G] {k : ℕ} (E : Fin k → Finset G) (F : Finset G)
    (δ : ℝ) {d : ℕ} (σ : G → Equiv.Perm (Fin d)) {m : ℕ} (idx : Fin m → Fin k)
    (c : Fin m → Fin d) (D' : Fin m → Finset G) : Prop :=
  (∀ t, c t ∈ soficGoodSet E F σ) ∧
    Function.Injective (fun t : Fin m ↦ (idx t, c t)) ∧
    (∀ t, D' t ⊆ E (idx t)) ∧
    (∀ t, ((1 - δ) * ((E (idx t)).card : ℝ)) ≤ ((D' t).card : ℝ)) ∧
    Pairwise (fun t₁ t₂ : Fin m ↦
      _root_.Disjoint ((D' t₁).image fun s ↦ σ s (c t₁)) ((D' t₂).image fun s ↦ σ s (c t₂)))

theorem isSoficQuasitiling_def {G : Type*} [Group G] {k : ℕ} (E : Fin k → Finset G) (F : Finset G)
    (δ : ℝ) {d : ℕ} (σ : G → Equiv.Perm (Fin d)) {m : ℕ} (idx : Fin m → Fin k)
    (c : Fin m → Fin d) (D' : Fin m → Finset G) :
    IsSoficQuasitiling E F δ σ idx c D' =
      ((∀ t, c t ∈ soficGoodSet E F σ) ∧
        Function.Injective (fun t : Fin m ↦ (idx t, c t)) ∧
        (∀ t, D' t ⊆ E (idx t)) ∧
        (∀ t, ((1 - δ) * ((E (idx t)).card : ℝ)) ≤ ((D' t).card : ℝ)) ∧
        Pairwise (fun t₁ t₂ : Fin m ↦
          _root_.Disjoint ((D' t₁).image fun s ↦ σ s (c t₁))
            ((D' t₂).image fun s ↦ σ s (c t₂)))) := rfl

@[simp, grind =]
theorem isSoficQuasitiling_iff {G : Type*} [Group G] {k : ℕ} {E : Fin k → Finset G}
    {F : Finset G} {δ : ℝ} {d : ℕ} {σ : G → Equiv.Perm (Fin d)} {m : ℕ}
    {idx : Fin m → Fin k} {c : Fin m → Fin d} {D' : Fin m → Finset G} :
    IsSoficQuasitiling E F δ σ idx c D' ↔
      (∀ t, c t ∈ soficGoodSet E F σ) ∧
        Function.Injective (fun t : Fin m ↦ (idx t, c t)) ∧
        (∀ t, D' t ⊆ E (idx t)) ∧
        (∀ t, ((1 - δ) * ((E (idx t)).card : ℝ)) ≤ ((D' t).card : ℝ)) ∧
        Pairwise (fun t₁ t₂ : Fin m ↦
          _root_.Disjoint ((D' t₁).image fun s ↦ σ s (c t₁))
            ((D' t₂).image fun s ↦ σ s (c t₂))) := Iff.rfl

private lemma exists_sofic_greedy_step {G : Type*} {d : ℕ}
    {σ : G → Equiv.Perm (Fin d)} {E : Finset G} (hE : E.Nonempty) {Ω : Finset (Fin d)}
    (hΩ_inj : ∀ c ∈ Ω, Set.InjOn (fun s : G ↦ σ s c) (E : Set G)) {δ : ℝ} (hδ : δ < 1)
    (W : Finset (Fin d)) :
    ∃ (W' : Finset (Fin d)) (q : ℕ) (c : Fin q → Fin d) (D' : Fin q → Finset G),
      W ⊆ W' ∧ (∀ a, c a ∈ Ω) ∧ Function.Injective c ∧ (∀ a, D' a ⊆ E) ∧
      (∀ a, ((1 - δ) * (E.card : ℝ)) ≤ ((D' a).card : ℝ)) ∧
      (∀ a, _root_.Disjoint W ((D' a).image fun s ↦ σ s (c a))) ∧
      Pairwise (fun a₁ a₂ : Fin q ↦
        _root_.Disjoint ((D' a₁).image fun s ↦ σ s (c a₁)) ((D' a₂).image fun s ↦ σ s (c a₂))) ∧
      W' = W ∪ Finset.univ.biUnion (fun a ↦ (D' a).image fun s ↦ σ s (c a)) ∧
      W' = W ∪ Finset.univ.biUnion (fun a ↦ E.image fun s ↦ σ s (c a)) ∧
      (∀ g ∈ Ω, δ * (E.card : ℝ) < (((E.image fun s ↦ σ s g) ∩ W').card : ℝ)) := by
  classical
  suffices ∀ (fuel : ℕ) (W₀ : Finset (Fin d)), d - W₀.card ≤ fuel →
      ∃ (W' : Finset (Fin d)) (q : ℕ) (c : Fin q → Fin d) (D' : Fin q → Finset G),
        W₀ ⊆ W' ∧ (∀ a, c a ∈ Ω) ∧ Function.Injective c ∧ (∀ a, D' a ⊆ E) ∧
        (∀ a, ((1 - δ) * (E.card : ℝ)) ≤ ((D' a).card : ℝ)) ∧
        (∀ a, _root_.Disjoint W₀ ((D' a).image fun s ↦ σ s (c a))) ∧
        Pairwise (fun a₁ a₂ : Fin q ↦
          _root_.Disjoint ((D' a₁).image fun s ↦ σ s (c a₁))
            ((D' a₂).image fun s ↦ σ s (c a₂))) ∧
        W' = W₀ ∪ Finset.univ.biUnion (fun a ↦ (D' a).image fun s ↦ σ s (c a)) ∧
        W' = W₀ ∪ Finset.univ.biUnion (fun a ↦ E.image fun s ↦ σ s (c a)) ∧
        (∀ g ∈ Ω, δ * (E.card : ℝ) < (((E.image fun s ↦ σ s g) ∩ W').card : ℝ)) from
    this (d - W.card) W le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro W₀ hfuel
    have hcard_le : W₀.card ≤ d := (Finset.card_le_univ W₀).trans_eq (Fintype.card_fin d)
    have hW_eq : W₀ = Finset.univ := Finset.eq_univ_of_card W₀ (by rw [Fintype.card_fin]; omega)
    by_cases htest : ∃ g ∈ Ω, (((E.image fun s ↦ σ s g) ∩ W₀).card : ℝ) ≤ δ * (E.card : ℝ)
    · obtain ⟨g, hgΩ, hg⟩ := htest
      rw [hW_eq, Finset.inter_univ, Finset.card_image_of_injOn (hΩ_inj g hgΩ)] at hg
      have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
      exact absurd hg (not_le.mpr (by nlinarith))
    · push Not at htest
      exact ⟨W₀, 0, Fin.elim0, Fin.elim0, Finset.Subset.rfl, fun a ↦ a.elim0, fun a ↦ a.elim0,
        fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0,
        by simp, by simp, htest⟩
  | succ fuel ih =>
    intro W₀ hfuel
    by_cases htest : ∃ g ∈ Ω, (((E.image fun s ↦ σ s g) ∩ W₀).card : ℝ) ≤ δ * (E.card : ℝ)
    · obtain ⟨g₀, hg₀Ω, hg₀⟩ := htest
      let T₀ : Finset (Fin d) := E.image fun s ↦ σ s g₀
      let D'₀ : Finset G := E.filter fun s ↦ σ s g₀ ∉ W₀
      let D₀ : Finset (Fin d) := D'₀.image fun s ↦ σ s g₀
      have hD₀_eq : D₀ = T₀ \ W₀ := by
        ext v; simp only [D₀, D'₀, T₀, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨s, ⟨hs, hn⟩, hv⟩ ↦ ⟨⟨s, hs, hv⟩, hv ▸ hn⟩,
          fun ⟨⟨s, hs, hv⟩, hn⟩ ↦ ⟨s, ⟨hs, hv.symm ▸ hn⟩, hv⟩⟩
      have hT₀_card : T₀.card = E.card := Finset.card_image_of_injOn (hΩ_inj g₀ hg₀Ω)
      have hD₀_card_eq : D₀.card = D'₀.card :=
        Finset.card_image_of_injOn ((hΩ_inj g₀ hg₀Ω).mono (Finset.filter_subset _ E))
      have hD'₀_card : ((1 - δ) * (E.card : ℝ)) ≤ (D'₀.card : ℝ) := by
        have hsplit : D₀.card + (T₀ ∩ W₀).card = E.card := by
          rw [hD₀_eq]; exact (Finset.card_sdiff_add_card_inter T₀ W₀).trans hT₀_card
        have hsplitR : (D'₀.card : ℝ) + ((T₀ ∩ W₀).card : ℝ) = (E.card : ℝ) := by
          rw [← hD₀_card_eq]; exact_mod_cast hsplit
        linarith
      have hD₀_pos : 0 < D₀.card := by
        have hposR : (0 : ℝ) < (D'₀.card : ℝ) := by
          nlinarith [show (0 : ℝ) < (E.card : ℝ) from Nat.cast_pos.mpr hE.card_pos]
        rw [hD₀_card_eq]; exact_mod_cast hposR
      let W₁ : Finset (Fin d) := W₀ ∪ D₀
      have hdisj₀ : _root_.Disjoint W₀ D₀ := hD₀_eq ▸ disjoint_sdiff_self_right
      have hcard_W₁ : W₁.card = W₀.card + D₀.card := Finset.card_union_of_disjoint hdisj₀
      have hcard_le : W₁.card ≤ d := (Finset.card_le_univ W₁).trans_eq (Fintype.card_fin d)
      have hW₁_T₀ : W₁ = W₀ ∪ T₀ := by dsimp [W₁]; rw [hD₀_eq, Finset.union_sdiff_self_eq_union]
      obtain ⟨W', q, c, D', hW₁_sub, hc_Ω, hc_inj, hD'_sub, hD'_card, hD'_disj, hD'_pair,
          hW'_D, hW'_T, hmax⟩ := ih W₁ (by omega)
      have hg₀_ne : ∀ a : Fin q, g₀ ≠ c a := fun a heq ↦ by
        have hsubT₀ : T₀ ⊆ W₁ := hW₁_T₀ ▸ Finset.subset_union_right
        have hne_emp : (D' a).Nonempty := Finset.card_pos.mp (by
          have hposR : (0 : ℝ) < ((D' a).card : ℝ) := by
            nlinarith [hD'_card a, show (0 : ℝ) < (E.card : ℝ) from Nat.cast_pos.mpr hE.card_pos]
          exact_mod_cast hposR)
        obtain ⟨s, hs⟩ := hne_emp
        have hm1 : σ s (c a) ∈ W₁ :=
          hsubT₀ (heq ▸ Finset.mem_image_of_mem _ (hD'_sub a hs))
        exact Finset.disjoint_left.mp (hD'_disj a) hm1 (Finset.mem_image_of_mem _ hs)
      refine ⟨W', q + 1, Fin.cons g₀ c, Fin.cons D'₀ D',
        Finset.subset_union_left.trans hW₁_sub, Fin.cases hg₀Ω hc_Ω, ?_,
        Fin.cases (Finset.filter_subset _ E) hD'_sub, Fin.cases hD'₀_card hD'_card,
        Fin.cases hdisj₀ (fun a ↦ (hD'_disj a).mono_left Finset.subset_union_left),
        ?_, ?_, ?_, hmax⟩
      · refine Fin.cases ?_ (fun a₁ ↦ Fin.cases ?_ fun a₂ h ↦ congrArg Fin.succ (hc_inj h))
        · exact Fin.cases (fun _ ↦ rfl) fun a₂ h ↦ (hg₀_ne a₂ h).elim
        · exact fun h ↦ (hg₀_ne a₁ h.symm).elim
      · refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) fun a₂ _ ↦
          (hD'_disj a₂).mono_left Finset.subset_union_right) fun a₁ ↦
          Fin.cases (fun _ ↦ ((hD'_disj a₁).mono_left Finset.subset_union_right).symm)
            fun a₂ hne ↦ hD'_pair fun h ↦ hne (congrArg Fin.succ h)
      · rw [hW'_D]; ext x
        simp only [W₁, D₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]; tauto
      · rw [hW'_T, hW₁_T₀]; ext x
        simp only [T₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]; tauto
    · push Not at htest
      exact ⟨W₀, 0, Fin.elim0, Fin.elim0, Finset.Subset.rfl, fun a ↦ a.elim0, fun a ↦ a.elim0,
        fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0,
        by simp, by simp, htest⟩

private lemma sum_card_sofic_tile_inter {G : Type*} {d : ℕ}
    (σ : G → Equiv.Perm (Fin d)) (E : Finset G) (Z : Finset (Fin d)) :
    ∑ g : Fin d, ((E.image fun s ↦ σ s g) ∩ Z).card ≤ E.card * Z.card := by
  classical
  calc ∑ g : Fin d, ((E.image fun s ↦ σ s g) ∩ Z).card
      ≤ ∑ g : Fin d, ∑ s ∈ E, if σ s g ∈ Z then 1 else 0 := Finset.sum_le_sum fun g _ ↦ by
        have hsub : (E.image fun s ↦ σ s g) ∩ Z ⊆ (E.filter fun s ↦ σ s g ∈ Z).image
            (fun s ↦ σ s g) := fun v hv ↦ by
          rcases Finset.mem_inter.mp hv with ⟨himg, hvZ⟩
          rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, hvZ⟩)
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans_eq (by rw [Finset.card_filter]))
    _ = ∑ s ∈ E, ∑ g : Fin d, if σ s g ∈ Z then 1 else 0 := Finset.sum_comm
    _ = ∑ _s ∈ E, Z.card := Finset.sum_congr rfl fun s _ ↦ by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun g _ ↦ σ s g)
          (fun g hg ↦ (Finset.mem_filter.mp hg).2)
          (fun _ _ _ _ h ↦ (σ s).injective h)
          (fun v hv ↦ ⟨(σ s)⁻¹ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv]⟩,
            by simp⟩)
    _ = E.card * Z.card := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_sdiff_le_of_sofic_greedy_step {G : Type*} {d : ℕ}
    {σ : G → Equiv.Perm (Fin d)} {E : Finset G} (hE : E.Nonempty) {Ω W W' : Finset (Fin d)}
    (hΩ_inj : ∀ c ∈ Ω, Set.InjOn (fun s : G ↦ σ s c) (E : Set G)) {δ η : ℝ} (hδ₀ : 0 < δ)
    (hδ₈ : δ ≤ 1 / 8) {q : ℕ} {c : Fin q → Fin d} {D' : Fin q → Finset G}
    (hD'_sub : ∀ a, D' a ⊆ E) (hc_Ω : ∀ a, c a ∈ Ω)
    (hD'_card : ∀ a, ((1 - δ) * (E.card : ℝ)) ≤ ((D' a).card : ℝ))
    (hD'_disj : ∀ a, _root_.Disjoint W ((D' a).image fun s ↦ σ s (c a)))
    (hD'_pair : Pairwise (fun a₁ a₂ : Fin q ↦
      _root_.Disjoint ((D' a₁).image fun s ↦ σ s (c a₁)) ((D' a₂).image fun s ↦ σ s (c a₂))))
    (hW'_D : W' = W ∪ Finset.univ.biUnion (fun a ↦ (D' a).image fun s ↦ σ s (c a)))
    (hW'_T : W' = W ∪ Finset.univ.biUnion (fun a ↦ E.image fun s ↦ σ s (c a)))
    (hmax : ∀ g ∈ Ω, δ * (E.card : ℝ) < (((E.image fun s ↦ σ s g) ∩ W').card : ℝ))
    (hbdy : (((E.biUnion fun e ↦ W.image fun w ↦ (σ e)⁻¹ w) \ W).card : ℝ) ≤ η * (d : ℝ)) :
    ((Finset.univ \ W').card : ℝ) ≤
      ((Finset.univ \ W).card : ℝ) / (1 + 3 * δ / 4) + η * (d : ℝ) +
        ((Finset.univ \ Ω).card : ℝ) := by
  classical
  let U : Finset (Fin d) := Finset.univ \ W
  let U' : Finset (Fin d) := Finset.univ \ W'
  let B : Finset (Fin d) := (E.biUnion fun e ↦ W.image fun w ↦ (σ e)⁻¹ w) \ W
  let D : Fin q → Finset (Fin d) := fun a ↦ (D' a).image fun s ↦ σ s (c a)
  have hD_card : ∀ a, (D a).card = (D' a).card := fun a ↦
    Finset.card_image_of_injOn ((hΩ_inj (c a) (hc_Ω a)).mono (hD'_sub a))
  have hW'_card : W'.card = W.card + ∑ a : Fin q, (D' a).card := by
    rw [hW'_D, Finset.card_union_of_disjoint
      ((Finset.disjoint_biUnion_right W Finset.univ D).mpr fun a _ ↦ hD'_disj a),
      Finset.card_biUnion fun _ _ _ _ hne ↦ hD'_pair hne]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ hD_card a
  have hU_split : U.card = U'.card + ∑ a : Fin q, (D' a).card := by
    have h1 : U.card + W.card = d :=
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)).trans (Fintype.card_fin d)
    have h2 : U'.card + W'.card = d :=
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W')).trans (Fintype.card_fin d)
    omega
  have hq_bound : (1 - δ) * ((q : ℝ) * (E.card : ℝ)) ≤ (U.card : ℝ) - (U'.card : ℝ) := by
    have hsum : (q : ℝ) * ((1 - δ) * (E.card : ℝ)) ≤ ∑ a : Fin q, ((D' a).card : ℝ) := by
      calc (q : ℝ) * ((1 - δ) * (E.card : ℝ))
          = ∑ _a : Fin q, ((1 - δ) * (E.card : ℝ)) := by simp
        _ ≤ ∑ a : Fin q, ((D' a).card : ℝ) := Finset.sum_le_sum fun a _ ↦ hD'_card a
    have hcast : (U.card : ℝ) = (U'.card : ℝ) + ∑ a : Fin q, ((D' a).card : ℝ) := by
      exact_mod_cast hU_split
    linarith
  let Z : Finset (Fin d) := Finset.univ.biUnion fun a ↦ E.image fun s ↦ σ s (c a)
  have hZ_card : Z.card ≤ q * E.card :=
    Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq (by simp))
  let Srem : Finset (Fin d) := (U' \ B) ∩ Ω
  have hsub_Z : ∀ g ∈ Srem, (E.image fun s ↦ σ s g) ∩ W' ⊆ (E.image fun s ↦ σ s g) ∩ Z := by
    intro g hg x hx
    rcases Finset.mem_inter.mp hg with ⟨hgUB, _⟩
    rcases Finset.mem_sdiff.mp hgUB with ⟨hgU', hgB⟩
    rcases Finset.mem_inter.mp hx with ⟨hxE, hxW'⟩
    refine Finset.mem_inter.mpr ⟨hxE, (Finset.mem_union.mp (hW'_T ▸ hxW')).resolve_left
      fun hxW ↦ ?_⟩
    rcases Finset.mem_image.mp hxE with ⟨e, he, rfl⟩
    exact hgB (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he,
      Finset.mem_image.mpr ⟨σ e g, hxW, Equiv.symm_apply_apply (σ e) g⟩⟩,
      fun hgW ↦ (Finset.mem_sdiff.mp hgU').2 (hW'_D ▸ Finset.mem_union_left _ hgW)⟩)
  have hsum_lower :
      δ * (E.card : ℝ) * (Srem.card : ℝ) ≤ (E.card : ℝ) * ((q : ℝ) * (E.card : ℝ)) := by
    have h1 : δ * (E.card : ℝ) * (Srem.card : ℝ) ≤
        ∑ g ∈ Srem, (((E.image fun s ↦ σ s g) ∩ W').card : ℝ) :=
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring :
        δ * (E.card : ℝ) * (Srem.card : ℝ) = ∑ _g ∈ Srem, (δ * (E.card : ℝ))).trans_le
        (Finset.sum_le_sum fun g hg ↦ (hmax g (Finset.mem_inter.mp hg).2).le)
    have h2 : ∑ g ∈ Srem, ((E.image fun s ↦ σ s g) ∩ W').card ≤ E.card * (q * E.card) :=
      (Finset.sum_le_sum fun g hg ↦ Finset.card_le_card (hsub_Z g hg)).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
          ((sum_card_sofic_tile_inter σ E Z).trans (Nat.mul_le_mul_left E.card hZ_card)))
    exact h1.trans (by exact_mod_cast h2)
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hSrem_le : δ * (Srem.card : ℝ) ≤ (q : ℝ) * (E.card : ℝ) := by nlinarith
  have hU'_le_Srem :
      (U'.card : ℝ) - (B.card : ℝ) - ((Finset.univ \ Ω).card : ℝ) ≤ (Srem.card : ℝ) := by
    have hsub_u : U' ⊆ Srem ∪ B ∪ (Finset.univ \ Ω) := fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxB)
      · by_cases hxΩ : x ∈ Ω
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxB⟩, hxΩ⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxΩ⟩)
    have hnat : U'.card ≤ Srem.card + B.card + (Finset.univ \ Ω).card :=
      (Finset.card_le_card hsub_u).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hreal : (U'.card : ℝ) ≤ (Srem.card : ℝ) + (B.card : ℝ) + ((Finset.univ \ Ω).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have h1mδ : 0 ≤ 1 - δ := by linarith
  have hstep_a : δ * (1 - δ) * ((U'.card : ℝ) - (B.card : ℝ) - ((Finset.univ \ Ω).card : ℝ)) ≤
      (1 - δ) * ((q : ℝ) * (E.card : ℝ)) := by
    calc δ * (1 - δ) * ((U'.card : ℝ) - (B.card : ℝ) - ((Finset.univ \ Ω).card : ℝ))
        = (1 - δ) * (δ * ((U'.card : ℝ) - (B.card : ℝ) - ((Finset.univ \ Ω).card : ℝ))) := by ring
      _ ≤ (1 - δ) * (δ * (Srem.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU'_le_Srem hδ₀.le) h1mδ
      _ ≤ (1 - δ) * ((q : ℝ) * (E.card : ℝ)) := mul_le_mul_of_nonneg_left hSrem_le h1mδ
  let err : ℝ := η * (d : ℝ) + ((Finset.univ \ Ω).card : ℝ)
  have herr_ge : (B.card : ℝ) + ((Finset.univ \ Ω).card : ℝ) ≤ err := by dsimp [err]; linarith
  have herr_nn : 0 ≤ err := (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans herr_ge
  have hstep_b : δ * (1 - δ) * ((B.card : ℝ) + ((Finset.univ \ Ω).card : ℝ)) ≤
      (1 + 3 * δ / 4) * err :=
    (mul_le_mul_of_nonneg_left herr_ge (mul_nonneg hδ₀.le h1mδ)).trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ]) herr_nn)
  have hdenom_pos : 0 < 1 + 3 * δ / 4 := by linarith
  have hcoeff1 : (1 + 3 * δ / 4) * (U'.card : ℝ) ≤ (1 + δ - δ ^ 2) * (U'.card : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  have hdiv : (U'.card : ℝ) ≤ ((U.card : ℝ) + (1 + 3 * δ / 4) * err) / (1 + 3 * δ / 4) :=
    (le_div_iff₀ hdenom_pos).mpr (by linarith)
  exact hdiv.trans_eq (by dsimp [err]; rw [add_div, mul_div_cancel_left₀ _ hdenom_pos.ne']; ring)

/-- Multiscale greedy quasitiling restricted to an arbitrary subset `Ω ⊆ soficGoodSet E F σ`. -/
theorem exists_multiscale_quasitiling_on {G : Type*} [Group G] [DecidableEq G] {d : ℕ}
    {σ : G → Equiv.Perm (Fin d)} {F : Finset G} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8) :
    ∀ (k : ℕ) (E : Fin k → Finset G) (Ω : Finset (Fin d)),
      Ω ⊆ soficGoodSet E F σ →
      (∀ r, (E r).Nonempty) →
      (∀ r j : Fin k, j < r → ((((E j)⁻¹ * E r) \ E r).card : ℝ) ≤ (δ ^ 2 / 2) * ((E r).card : ℝ)) →
      ∃ (W : Finset (Fin d)) (m : ℕ) (idx : Fin m → Fin k) (c : Fin m → Fin d)
        (D' : Fin m → Finset G),
        (∀ t, c t ∈ Ω) ∧
        Function.Injective (fun t : Fin m ↦ (idx t, c t)) ∧
        (∀ t, D' t ⊆ E (idx t)) ∧
        (∀ t, ((1 - δ) * ((E (idx t)).card : ℝ)) ≤ ((D' t).card : ℝ)) ∧
        Pairwise (fun t₁ t₂ : Fin m ↦
          _root_.Disjoint ((D' t₁).image fun s ↦ σ s (c t₁))
            ((D' t₂).image fun s ↦ σ s (c t₂))) ∧
        W = Finset.univ.biUnion (fun t ↦ (D' t).image fun s ↦ σ s (c t)) ∧
        W = Finset.univ.biUnion (fun t ↦ (E (idx t)).image fun s ↦ σ s (c t)) ∧
        ((Finset.univ \ W).card : ℝ) ≤ (d : ℝ) / (1 + 3 * δ / 4) ^ k +
          (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) *
            (δ ^ 2 * (d : ℝ) + ((Finset.univ \ Ω).card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro _ Ω _ _ _
    exact ⟨∅, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0,
      fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro E Ω hΩ_good hE_ne hE_inv
    have hΩ_succ : Ω ⊆ soficGoodSet (fun j : Fin k ↦ E j.succ) F σ := fun c hc ↦ by
      have hg := mem_soficGoodSet_iff.mp (hΩ_good hc)
      exact mem_soficGoodSet_iff.mpr ⟨fun j ↦ hg.1 j.succ,
        fun r j hjr ↦ hg.2.1 r.succ j.succ (Fin.succ_lt_succ_iff.mpr hjr),
        fun j ↦ hg.2.2 j.succ⟩
    obtain ⟨W₀, m₀, idx₀, c₀, D'₀, hc₀_Ω, hinj₀, hD'₀_sub, hD'₀_card, hD'₀_pair,
        hW₀_D, hW₀_T, hU₀_le⟩ :=
      ih (fun j ↦ E j.succ) Ω hΩ_succ (fun j ↦ hE_ne j.succ)
        (fun r j hjr ↦ hE_inv r.succ j.succ (Fin.succ_lt_succ_iff.mpr hjr))
    have hsum_E_le : ∑ t : Fin m₀, ((E (idx₀ t).succ).card : ℝ) ≤ 2 * (d : ℝ) := by
      have hW₀_card : W₀.card = ∑ t : Fin m₀, (D'₀ t).card := by
        rw [hW₀_D, Finset.card_biUnion fun _ _ _ _ hab ↦ hD'₀_pair hab]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.card_image_of_injOn
          (((mem_soficGoodSet_iff.mp (hΩ_good (hc₀_Ω t))).1 (idx₀ t).succ).mono (hD'₀_sub t))
      have h1 : (1 - δ) * ∑ t : Fin m₀, ((E (idx₀ t).succ).card : ℝ) ≤ (W₀.card : ℝ) := by
        rw [Finset.mul_sum, hW₀_card, Nat.cast_sum]; exact Finset.sum_le_sum fun t _ ↦ hD'₀_card t
      have hW₀_le : (W₀.card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Finset.card_le_univ W₀).trans_eq (Fintype.card_fin d)
      have hsum_nn : 0 ≤ ∑ t : Fin m₀, ((E (idx₀ t).succ).card : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith
    have hbdy_W₀ :
        ((((E 0).biUnion fun e ↦ W₀.image fun w ↦ (σ e)⁻¹ w) \ W₀).card : ℝ) ≤ δ ^ 2 * (d : ℝ) := by
      have hsub_bdy : ((E 0).biUnion fun e ↦ W₀.image fun w ↦ (σ e)⁻¹ w) \ W₀ ⊆
          Finset.univ.biUnion fun t : Fin m₀ ↦
            (((E 0)⁻¹ * E (idx₀ t).succ) \ E (idx₀ t).succ).image fun s ↦ σ s (c₀ t) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyU, hynot⟩
        rcases Finset.mem_biUnion.mp hyU with ⟨e₁, he₁, hyimg⟩
        rcases Finset.mem_image.mp hyimg with ⟨w, hwW₀, rfl⟩
        rw [hW₀_T, Finset.mem_biUnion] at hwW₀
        rcases hwW₀ with ⟨t, _, hwT⟩
        rcases Finset.mem_image.mp hwT with ⟨e₂, he₂, rfl⟩
        have hcgood := mem_soficGoodSet_iff.mp (hΩ_good (hc₀_Ω t))
        have hstep := hcgood.2.1 (idx₀ t).succ 0 (Fin.succ_pos _) e₁ he₁ e₂ he₂
        rw [hstep] at hynot ⊢
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
          Finset.mem_image.mpr ⟨e₁⁻¹ * e₂, Finset.mem_sdiff.mpr
            ⟨Finset.mem_mul.mpr ⟨e₁⁻¹, Finset.inv_mem_inv he₁, e₂, he₂, rfl⟩,
              fun hmem ↦ hynot ?_⟩, rfl⟩⟩
        rw [hW₀_T]
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ hmem⟩
      calc ((((E 0).biUnion fun e ↦ W₀.image fun w ↦ (σ e)⁻¹ w) \ W₀).card : ℝ)
          ≤ ∑ t : Fin m₀, ((((E 0)⁻¹ * E (idx₀ t).succ) \ E (idx₀ t).succ).card : ℝ) := by
            have h1 := (Finset.card_le_card hsub_bdy).trans Finset.card_biUnion_le
            have h2 := Finset.sum_le_sum fun t : Fin m₀ ↦ fun (_ : t ∈ Finset.univ) ↦
              (Finset.card_image_le :
                ((((E 0)⁻¹ * E (idx₀ t).succ) \ E (idx₀ t).succ).image fun s ↦ σ s (c₀ t)).card ≤ _)
            exact_mod_cast h1.trans h2
        _ ≤ ∑ t : Fin m₀, (δ ^ 2 / 2) * ((E (idx₀ t).succ).card : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ hE_inv (idx₀ t).succ 0 (Fin.succ_pos _)
        _ = (δ ^ 2 / 2) * ∑ t : Fin m₀, ((E (idx₀ t).succ).card : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (δ ^ 2 / 2) * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_left hsum_E_le (by positivity)
        _ = δ ^ 2 * (d : ℝ) := by ring
    have hΩ_inj0 : ∀ c ∈ Ω, Set.InjOn (fun s : G ↦ σ s c) (E 0 : Set G) :=
      fun c hc ↦ (mem_soficGoodSet_iff.mp (hΩ_good hc)).1 0
    obtain ⟨W', q, c₁, D'₁, -, hc₁_Ω, hc₁_inj, hD'₁_sub, hD'₁_card, hD'₁_disj, hD'₁_pair,
        hW'_D, hW'_T, hmax⟩ :=
      exists_sofic_greedy_step (hE_ne 0) hΩ_inj0 (by linarith : δ < 1) W₀
    have hstep_le := card_sdiff_le_of_sofic_greedy_step (hE_ne 0) hΩ_inj0 hδ₀ hδ₈ hD'₁_sub hc₁_Ω
      hD'₁_card hD'₁_disj hD'₁_pair hW'_D hW'_T hmax hbdy_W₀
    let e : Fin (m₀ + q) ≃ Fin m₀ ⊕ Fin q := finSumFinEquiv.symm
    let idx : Fin (m₀ + q) → Fin (k + 1) :=
      fun t ↦ Sum.elim (fun a ↦ (idx₀ a).succ) (fun _ ↦ 0) (e t)
    let c : Fin (m₀ + q) → Fin d := fun t ↦ Sum.elim c₀ c₁ (e t)
    let D' : Fin (m₀ + q) → Finset G := fun t ↦ Sum.elim D'₀ D'₁ (e t)
    refine ⟨W', m₀ + q, idx, c, D', fun t ↦ ?_, fun t₁ t₂ heq ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t₁ t₂ hne ↦ ?_, ?_, ?_, ?_⟩
    · rcases h : e t with a | b <;> simp [c, h, hc₀_Ω, hc₁_Ω]
    · apply e.injective
      rcases h₁ : e t₁ with a₁ | b₁ <;> rcases h₂ : e t₂ with a₂ | b₂
      · simp only [idx, c, h₁, h₂, Sum.elim_inl, Prod.mk.injEq, Fin.succ_inj] at heq
        exact congrArg Sum.inl (hinj₀ (Prod.ext heq.1 heq.2))
      · simp only [idx, h₁, h₂, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at heq
        exact absurd heq.1 (Fin.succ_ne_zero _)
      · simp only [idx, h₁, h₂, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at heq
        exact absurd heq.1.symm (Fin.succ_ne_zero _)
      · simp only [c, h₁, h₂, Sum.elim_inr, Prod.mk.injEq] at heq
        exact congrArg Sum.inr (hc₁_inj heq.2)
    · rcases h : e t with a | b <;> simp [idx, D', h, hD'₀_sub, hD'₁_sub]
    · rcases h : e t with a | b <;> simp [idx, D', h, hD'₀_card, hD'₁_card]
    · have he_ne : e t₁ ≠ e t₂ := e.injective.ne hne
      rcases h₁ : e t₁ with a₁ | b₁ <;> rcases h₂ : e t₂ with a₂ | b₂
      · rw [h₁, h₂] at he_ne
        simpa [c, D', h₁, h₂] using hD'₀_pair fun ha ↦ he_ne (congrArg Sum.inl ha)
      · simp only [c, D', h₁, h₂, Sum.elim_inl, Sum.elim_inr]
        exact (hD'₁_disj b₂).mono_left
          (hW₀_D ▸ Finset.subset_biUnion_of_mem (fun t ↦ (D'₀ t).image fun s ↦ σ s (c₀ t))
            (Finset.mem_univ a₁))
      · simp only [c, D', h₁, h₂, Sum.elim_inl, Sum.elim_inr]
        exact ((hD'₁_disj b₁).mono_left
          (hW₀_D ▸ Finset.subset_biUnion_of_mem (fun t ↦ (D'₀ t).image fun s ↦ σ s (c₀ t))
            (Finset.mem_univ a₂))).symm
      · rw [h₁, h₂] at he_ne
        simpa [c, D', h₁, h₂] using hD'₁_pair fun hb ↦ he_ne (congrArg Sum.inr hb)
    · rw [hW'_D, hW₀_D]; ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ h.elim
        (fun ⟨a, ha⟩ ↦ ⟨finSumFinEquiv (.inl a), by simpa [c, D', e] using ha⟩)
        (fun ⟨b, hb⟩ ↦ ⟨finSumFinEquiv (.inr b), by simpa [c, D', e] using hb⟩),
        fun ⟨t, ht⟩ ↦ by rcases h : e t with a | b
                         · exact .inl ⟨a, by simpa [c, D', h] using ht⟩
                         · exact .inr ⟨b, by simpa [c, D', h] using ht⟩⟩
    · rw [hW'_T, hW₀_T]; ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ h.elim
        (fun ⟨a, ha⟩ ↦ ⟨finSumFinEquiv (.inl a), by simpa [idx, c, e] using ha⟩)
        (fun ⟨b, hb⟩ ↦ ⟨finSumFinEquiv (.inr b), by simpa [idx, c, e] using hb⟩),
        fun ⟨t, ht⟩ ↦ by rcases h : e t with a | b
                         · exact .inl ⟨a, by simpa [idx, c, h] using ht⟩
                         · exact .inr ⟨b, by simpa [idx, c, h] using ht⟩⟩
    · have hdenom_pos : 0 < 1 + 3 * δ / 4 := by linarith
      let err : ℝ := δ ^ 2 * (d : ℝ) + ((Finset.univ \ Ω).card : ℝ)
      calc ((Finset.univ \ W').card : ℝ)
          ≤ ((Finset.univ \ W₀).card : ℝ) / (1 + 3 * δ / 4) + err := by
            dsimp [err]; linarith [hstep_le]
        _ ≤ ((d : ℝ) / (1 + 3 * δ / 4) ^ k +
              (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) * err) /
                (1 + 3 * δ / 4) + err := by gcongr
        _ = (d : ℝ) / (1 + 3 * δ / 4) ^ (k + 1) +
              (1 + (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) / (1 + 3 * δ / 4)) * err := by
            rw [add_div, div_div, ← pow_succ]; ring
        _ = (d : ℝ) / (1 + 3 * δ / 4) ^ (k + 1) +
              (∑ s ∈ Finset.range (k + 1), 1 / (1 + 3 * δ / 4) ^ s) * err := by
            congr 2; rw [Finset.sum_range_succ', pow_zero, div_one, Finset.sum_div]
            have hsum_eq : ∑ x ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ x / (1 + 3 * δ / 4) =
                ∑ x ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ (x + 1) :=
              Finset.sum_congr rfl fun x _ ↦ by rw [div_div, ← pow_succ]
            rw [hsum_eq, add_comm]

/-- **Elek–Szabó / Kerr–Li multiscale greedy sofic quasitiling theorem**: for `0 < δ ≤ 1/8` and
nonempty nested Følner shapes `E : Fin k → Finset G` satisfying
`#(((E j)⁻¹ * E r) \ E r) ≤ (δ^2 / 2) * #(E r)` for `j < r`, any finite permutation model
`σ : G → Equiv.Perm (Fin d)` admits a multiscale `(E, F, δ)`-quasitiling whose covered set `W`
equals the union of full tiles and satisfies the geometric uncovered-vertex bound. -/
theorem exists_isSoficQuasitiling {G : Type*} [Group G] [DecidableEq G] {k : ℕ}
    (E : Fin k → Finset G) (F : Finset G) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8)
    (hE_ne : ∀ r, (E r).Nonempty)
    (hE_inv : ∀ r j : Fin k, j < r →
      ((((E j)⁻¹ * E r) \ E r).card : ℝ) ≤ (δ ^ 2 / 2) * ((E r).card : ℝ))
    {d : ℕ} (σ : G → Equiv.Perm (Fin d)) :
    ∃ (W : Finset (Fin d)) (m : ℕ) (idx : Fin m → Fin k) (c : Fin m → Fin d)
      (D' : Fin m → Finset G),
      IsSoficQuasitiling E F δ σ idx c D' ∧
      W = Finset.univ.biUnion (fun t ↦ (D' t).image fun s ↦ σ s (c t)) ∧
      W = Finset.univ.biUnion (fun t ↦ (E (idx t)).image fun s ↦ σ s (c t)) ∧
      ((Finset.univ \ W).card : ℝ) ≤ (d : ℝ) / (1 + 3 * δ / 4) ^ k +
        (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) *
          (δ ^ 2 * (d : ℝ) + ((Finset.univ \ soficGoodSet E F σ).card : ℝ)) := by
  obtain ⟨W, m, idx, c, D', hc, hinj, hsub, hcard, hpair, hWD, hWT, hbound⟩ :=
    exists_multiscale_quasitiling_on (σ := σ) (F := F) hδ₀ hδ₈ k E (soficGoodSet E F σ)
      Finset.Subset.rfl hE_ne hE_inv
  exact ⟨W, m, idx, c, D', ⟨hc, hinj, hsub, hcard, hpair⟩, hWD, hWT, hbound⟩

end MultiscaleQuasitiling

/-! ### 3. Forward block-encoding equivariance and backward Markov bad-coordinate bound -/

section QuasitilingBridges

namespace IsSoficQuasitiling

variable {G X : Type*} [Group G] {k : ℕ} {E : Fin k → Finset G} {F : Finset G} {δ : ℝ}
  {d : ℕ} {σ : G → Equiv.Perm (Fin d)} {m : ℕ} {idx : Fin m → Fin k} {c : Fin m → Fin d}
  {D' : Fin m → Finset G}

/-- Center `c t` of tile `t` lies in `soficGoodSet E F σ`. -/
theorem mem_soficGoodSet (hQ : IsSoficQuasitiling E F δ σ idx c D') (t : Fin m) :
    c t ∈ soficGoodSet E F σ := hQ.1 t

/-- Injectivity of `s ↦ σ s (c t)` on `E (idx t)` for every tile `t`. -/
theorem injOn_tile (hQ : IsSoficQuasitiling E F δ σ idx c D') (t : Fin m) :
    Set.InjOn (fun s : G ↦ σ s (c t)) (E (idx t) : Set G) :=
  (mem_soficGoodSet_iff.mp (hQ.1 t)).1 (idx t)

/-- Covered vertex finset $W = \bigsqcup_{t} \{\sigma(s)(c_t) \mid s \in D'_t\}$. -/
def coveredFinset (_hQ : IsSoficQuasitiling E F δ σ idx c D') : Finset (Fin d) :=
  Finset.univ.biUnion fun t ↦ (D' t).image fun s ↦ σ s (c t)

/-- Exact cardinality identity `#W = ∑ t, #(D' t)` from pairwise disjointness and injectivity. -/
theorem card_coveredFinset (hQ : IsSoficQuasitiling E F δ σ idx c D') :
    hQ.coveredFinset.card = ∑ t : Fin m, (D' t).card := by
  dsimp [coveredFinset]
  rw [Finset.card_biUnion fun _ _ _ _ hne ↦ hQ.2.2.2.2 hne]
  exact Finset.sum_congr rfl fun t _ ↦
    Finset.card_image_of_injOn ((hQ.injOn_tile t).mono (hQ.2.2.1 t))

/-- Unique decomposition of covered vertices: if $\sigma(s_1)(c_{t_1}) = \sigma(s_2)(c_{t_2})$ with
$s_1 \in D'_{t_1}$ and $s_2 \in D'_{t_2}$, then $t_1 = t_2$ and $s_1 = s_2$. -/
theorem eq_and_eq_of_tile_eq (hQ : IsSoficQuasitiling E F δ σ idx c D')
    {t₁ t₂ : Fin m} {s₁ s₂ : G} (hs₁ : s₁ ∈ D' t₁) (hs₂ : s₂ ∈ D' t₂)
    (heq : σ s₁ (c t₁) = σ s₂ (c t₂)) : t₁ = t₂ ∧ s₁ = s₂ := by
  have ht : t₁ = t₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hQ.2.2.2.2 hne) (Finset.mem_image_of_mem _ hs₁)
      (heq ▸ Finset.mem_image_of_mem _ hs₂)
  subst ht
  exact ⟨rfl, hQ.injOn_tile t₁ (hQ.2.2.1 t₁ hs₁) (hQ.2.2.1 t₁ hs₂) heq⟩

/-- The forward block-encoding map $\Phi_{\mathcal{Q}, x_0} : (\mathrm{Fin}\,m \to X) \to
(\mathrm{Fin}\,d \to X)$ sending $x$ at coordinate $v = \sigma(s)(c_t)$ ($s \in D'_t$) to
$s \cdot x_t$, and at $v \notin W$ to $x_0$. -/
noncomputable def blockEncode [SMul G X] (_hQ : IsSoficQuasitiling E F δ σ idx c D')
    (x₀ : X) (x : Fin m → X) (v : Fin d) : X :=
  let := Classical.propDecidable
  if hv : ∃ (t : Fin m) (s : G), s ∈ D' t ∧ σ s (c t) = v then
    hv.choose_spec.choose • x hv.choose
  else x₀

theorem blockEncode_def [SMul G X] (hQ : IsSoficQuasitiling E F δ σ idx c D')
    (x₀ : X) (x : Fin m → X) (v : Fin d) :
    hQ.blockEncode x₀ x v =
      let := Classical.propDecidable
      if hv : ∃ (t : Fin m) (s : G), s ∈ D' t ∧ σ s (c t) = v then
        hv.choose_spec.choose • x hv.choose
      else x₀ := rfl

/-- Evaluation of `blockEncode` on a tile coordinate `v = σ s (c t)` with `s ∈ D' t`. -/
theorem blockEncode_apply_tile [SMul G X] (hQ : IsSoficQuasitiling E F δ σ idx c D')
    (x₀ : X) (x : Fin m → X) {t : Fin m} {s : G} (hs : s ∈ D' t) :
    hQ.blockEncode x₀ x (σ s (c t)) = s • x t := by
  have hv : ∃ (t' : Fin m) (s' : G), s' ∈ D' t' ∧ σ s' (c t') = σ s (c t) := ⟨t, s, hs, rfl⟩
  have hval : hQ.blockEncode x₀ x (σ s (c t)) = hv.choose_spec.choose • x hv.choose :=
    dite_eq_left_of_eq_true (eq_true hv)
  rw [hval]
  have heq := hQ.eq_and_eq_of_tile_eq hv.choose_spec.choose_spec.1 hs hv.choose_spec.choose_spec.2
  rw [heq.2, heq.1]

/-- Evaluation of `blockEncode` outside `coveredFinset`. -/
theorem blockEncode_apply_notMem [SMul G X] (hQ : IsSoficQuasitiling E F δ σ idx c D')
    (x₀ : X) (x : Fin m → X) {v : Fin d} (hv : v ∉ hQ.coveredFinset) :
    hQ.blockEncode x₀ x v = x₀ := by
  have hnot : ¬ ∃ (t : Fin m) (s : G), s ∈ D' t ∧ σ s (c t) = v := by
    rintro ⟨t, s, hs, rfl⟩
    exact hv (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ hs⟩)
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Continuity of `blockEncode` into the product topology whenever `G` acts by continuous maps. -/
theorem continuous_blockEncode [TopologicalSpace X] [SMul G X] [ContinuousConstSMul G X]
    (hQ : IsSoficQuasitiling E F δ σ idx c D') (x₀ : X) :
    Continuous (hQ.blockEncode x₀) := by
  refine continuous_pi fun v ↦ ?_
  by_cases hv : ∃ (t : Fin m) (s : G), s ∈ D' t ∧ σ s (c t) = v
  · have heq : (fun x : Fin m → X ↦ hQ.blockEncode x₀ x v) =
        fun x ↦ hv.choose_spec.choose • x hv.choose :=
      funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hv)
    rw [heq]; exact (continuous_const_smul _).comp (continuous_apply _)
  · have heq : (fun x : Fin m → X ↦ hQ.blockEncode x₀ x v) = fun _ ↦ x₀ :=
      funext fun _ ↦ dite_eq_right_of_eq_false (eq_false hv)
    rw [heq]; exact continuous_const

/-- Pointwise $\ell^\infty$ expansion on every tile coordinate $s \in D'_t$:
$\rho(s \cdot x_t, s \cdot y_t) \le \rho_\infty(\Phi(x), \Phi(y))$. -/
theorem le_prodDistInfty_blockEncode [SMul G X] (hQ : IsSoficQuasitiling E F δ σ idx c D')
    (ρ : X → X → ℝ) (x₀ : X) (x y : Fin m → X) {t : Fin m} {s : G} (hs : s ∈ D' t) :
    ρ (s • x t) (s • y t) ≤ prodDistInfty ρ (hQ.blockEncode x₀ x) (hQ.blockEncode x₀ y) := by
  simpa [hQ.blockEncode_apply_tile x₀ x hs, hQ.blockEncode_apply_tile x₀ y hs] using
    le_prodDistInfty ρ (hQ.blockEncode x₀ x) (hQ.blockEncode x₀ y) (σ s (c t))

/-- **Forward block-encoding $\ell^2$-equivariance bound**: for `0 < d`, `0 ≤ δ ≤ 1/2`, `0 ≤ ρ ≤ M`
vanishing on the diagonal, and Følner boundary bound `#((f • E r) \ E r) ≤ θ * #(E r)`, every
encoded configuration `φ = hQ.blockEncode x₀ x` satisfies
$\rho_2(\varphi \circ \sigma(f), f \cdot \varphi) \le M \sqrt{\#((\mathrm{Fin}\,d) \setminus W) / d
+ 2(\delta + \theta)}$ for all $f \in F$. -/
theorem prodDistL2_blockEncode_le [DecidableEq G] [MulAction G X]
    (hQ : IsSoficQuasitiling E F δ σ idx c D') (hd : 0 < d) (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 1 / 2)
    {ρ : X → X → ℝ} (h0 : ∀ a b, 0 ≤ ρ a b) (hself : ∀ a, ρ a a = 0) {M : ℝ}
    (hM : ∀ a b, ρ a b ≤ M) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hbdy : ∀ r : Fin k, ∀ f ∈ F, (((f • E r) \ E r).card : ℝ) ≤ θ * ((E r).card : ℝ))
    (x₀ : X) (x : Fin m → X) {f : G} (hf : f ∈ F) :
    prodDistL2 ρ (hQ.blockEncode x₀ x ∘ σ f) (fun v ↦ f • hQ.blockEncode x₀ x v) ≤
      M * √((((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d : ℝ)) + 2 * (δ + θ)) := by
  have hM₀ : 0 ≤ M := (h0 x₀ x₀).trans (hM x₀ x₀)
  let φ : Fin d → X := hQ.blockEncode x₀ x
  let G_set : Finset (Fin d) := Finset.univ.biUnion fun t : Fin m ↦
    ((D' t).filter fun s ↦ f * s ∈ D' t).image fun s ↦ σ s (c t)
  have hzero_on_G : ∀ v ∈ G_set, ρ (φ (σ f v)) (f • φ v) = 0 := fun v hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨t, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨s, hsf, rfl⟩
    rcases Finset.mem_filter.mp hsf with ⟨hsD, hfsD⟩
    have hc_good := (mem_soficGoodSet_iff.mp (hQ.1 t)).2.2 (idx t) f hf s (hQ.2.2.1 t hsD)
    change ρ (hQ.blockEncode x₀ x (σ f (σ s (c t)))) (f • hQ.blockEncode x₀ x (σ s (c t))) = 0
    rw [hc_good, hQ.blockEncode_apply_tile x₀ x hfsD, hQ.blockEncode_apply_tile x₀ x hsD,
      mul_smul, hself]
  have hbad_tile_card : ∀ t : Fin m,
      (((D' t).filter fun s ↦ f * s ∉ D' t).card : ℝ) ≤ (δ + θ) * ((E (idx t)).card : ℝ) :=
    fun t ↦ by
      have hinj_f : Function.Injective (fun s : G ↦ f * s) := mul_right_injective f
      have hmap_sub : ((D' t).filter fun s ↦ f * s ∉ D' t).map ⟨fun s ↦ f * s, hinj_f⟩ ⊆
          (E (idx t) \ D' t) ∪ ((f • E (idx t)) \ E (idx t)) := fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨hsD, hfsnot⟩
        by_cases hmemE : f * s ∈ E (idx t)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmemE, hfsnot⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_smul_finset.mpr ⟨s, hQ.2.2.1 t hsD, rfl⟩, hmemE⟩)
      have hnat : ((D' t).filter fun s ↦ f * s ∉ D' t).card ≤
          (E (idx t) \ D' t).card + ((f • E (idx t)) \ E (idx t)).card := by
        rw [← Finset.card_map ⟨fun s : G ↦ f * s, hinj_f⟩]
        exact (Finset.card_le_card hmap_sub).trans (Finset.card_union_le _ _)
      have hsdiff_E : ((E (idx t) \ D' t).card : ℝ) ≤ δ * ((E (idx t)).card : ℝ) := by
        have hsp : ((E (idx t) \ D' t).card : ℝ) + ((D' t).card : ℝ) = ((E (idx t)).card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card (hQ.2.2.1 t)
        linarith [hQ.2.2.2.1 t]
      have hreal : (((D' t).filter fun s ↦ f * s ∉ D' t).card : ℝ) ≤
          ((E (idx t) \ D' t).card : ℝ) + (((f • E (idx t)) \ E (idx t)).card : ℝ) := by
        exact_mod_cast hnat
      linarith [hbdy (idx t) f hf]
  have hsum_E_le : ∑ t : Fin m, ((E (idx t)).card : ℝ) ≤ 2 * (d : ℝ) := by
    have h1 : (1 - δ) * ∑ t : Fin m, ((E (idx t)).card : ℝ) ≤ (hQ.coveredFinset.card : ℝ) := by
      rw [Finset.mul_sum, hQ.card_coveredFinset, Nat.cast_sum]
      exact Finset.sum_le_sum fun t _ ↦ hQ.2.2.2.1 t
    have h2 : (hQ.coveredFinset.card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have hnn : 0 ≤ ∑ t : Fin m, ((E (idx t)).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith
  have hcompl_sub : Finset.univ \ G_set ⊆ (Finset.univ \ hQ.coveredFinset) ∪
      Finset.univ.biUnion (fun t : Fin m ↦
        ((D' t).filter fun s ↦ f * s ∉ D' t).image fun s ↦ σ s (c t)) := fun v hv ↦ by
    rcases Finset.mem_sdiff.mp hv with ⟨_, hvG⟩
    by_cases hvW : v ∈ hQ.coveredFinset
    · rcases Finset.mem_biUnion.mp hvW with ⟨t, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨s, hsD, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hsD, fun hfs ↦ hvG
          (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hsD, hfs⟩)⟩)⟩)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvW⟩)
  have hcompl_card : ((Finset.univ \ G_set).card : ℝ) ≤
      ((Finset.univ \ hQ.coveredFinset).card : ℝ) + 2 * (δ + θ) * (d : ℝ) := by
    have hnat : (Finset.univ \ G_set).card ≤ (Finset.univ \ hQ.coveredFinset).card +
        ∑ t : Fin m, ((D' t).filter fun s ↦ f * s ∉ D' t).card :=
      (Finset.card_le_card hcompl_sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)) _))
    have hreal : ((Finset.univ \ G_set).card : ℝ) ≤ ((Finset.univ \ hQ.coveredFinset).card : ℝ) +
        ∑ t : Fin m, (((D' t).filter fun s ↦ f * s ∉ D' t).card : ℝ) := by exact_mod_cast hnat
    have hsum_bad : ∑ t : Fin m, (((D' t).filter fun s ↦ f * s ∉ D' t).card : ℝ) ≤
        2 * (δ + θ) * (d : ℝ) :=
      (Finset.sum_le_sum fun t _ ↦ hbad_tile_card t).trans
        (by rw [← Finset.mul_sum]
            exact (mul_le_mul_of_nonneg_left hsum_E_le (by linarith)).trans_eq (by ring))
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum_sq : ∑ v : Fin d, (ρ (φ (σ f v)) (f • φ v)) ^ 2 ≤
      M ^ 2 * (((Finset.univ \ hQ.coveredFinset).card : ℝ) + 2 * (δ + θ) * (d : ℝ)) := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ G_set)
      (f := fun v ↦ (ρ (φ (σ f v)) (f • φ v)) ^ 2)
    have h0G : ∑ v ∈ G_set, (ρ (φ (σ f v)) (f • φ v)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [hzero_on_G v hv]; ring
    have hleM : ∑ v ∈ Finset.univ \ G_set, (ρ (φ (σ f v)) (f • φ v)) ^ 2 ≤
        ((Finset.univ \ G_set).card : ℝ) * M ^ 2 :=
      (Finset.sum_le_sum fun v _ ↦ pow_le_pow_left₀ (h0 _ _) (hM _ _) 2).trans_eq (by simp)
    nlinarith [sq_nonneg M]
  rw [prodDistL2_def, ← Real.sqrt_sq hM₀, ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  calc (1 / (d : ℝ)) * ∑ v : Fin d, (ρ (φ (σ f v)) (f • φ v)) ^ 2
      ≤ (1 / (d : ℝ)) *
          (M ^ 2 * (((Finset.univ \ hQ.coveredFinset).card : ℝ) + 2 * (δ + θ) * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ = M ^ 2 * ((((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d : ℝ)) + 2 * (δ + θ)) := by
        field_simp [hd_pos.ne']

/-- Membership of `hQ.blockEncode x₀ x` in `Dynamics.soficMapSet` whenever the forward
equivariance bound does not exceed `τ`. -/
theorem blockEncode_mem_soficMapSet [DecidableEq G] [MulAction G X]
    (hQ : IsSoficQuasitiling E F δ σ idx c D') (hd : 0 < d) (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 1 / 2)
    {ρ : X → X → ℝ} (h0 : ∀ a b, 0 ≤ ρ a b) (hself : ∀ a, ρ a a = 0) {M : ℝ}
    (hM : ∀ a b, ρ a b ≤ M) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hbdy : ∀ r : Fin k, ∀ f ∈ F, (((f • E r) \ E r).card : ℝ) ≤ θ * ((E r).card : ℝ))
    {τ : ℝ}
    (hτ : M * √((((Finset.univ \ hQ.coveredFinset).card : ℝ) / (d : ℝ)) + 2 * (δ + θ)) ≤ τ)
    (x₀ : X) (x : Fin m → X) :
    hQ.blockEncode x₀ x ∈ soficMapSet G ρ F τ σ :=
  fun _ hf ↦ (hQ.prodDistL2_blockEncode_le hd hδ₀ hδ₂ h0 hself hM hθ₀ hbdy x₀ x hf).trans hτ

/-- The finset of bad tile coordinates $\mathrm{Bad}_{\mathcal{Q}}(\varphi, \eta) =
\bigsqcup_t \{\sigma(s)(c_t) \mid s \in D'_t,\; \eta \le \rho(\varphi(\sigma(s)(c_t)),
s \cdot \varphi(c_t))\}$. -/
noncomputable def badCoordFinset [SMul G X] (_hQ : IsSoficQuasitiling E F δ σ idx c D')
    (ρ : X → X → ℝ) (φ : Fin d → X) (η : ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.biUnion fun t : Fin m ↦
    ((D' t).filter fun s ↦ η ≤ ρ (φ (σ s (c t))) (s • φ (c t))).image fun s ↦ σ s (c t)

theorem badCoordFinset_def [SMul G X] (hQ : IsSoficQuasitiling E F δ σ idx c D')
    (ρ : X → X → ℝ) (φ : Fin d → X) (η : ℝ) :
    hQ.badCoordFinset ρ φ η = by
      classical
      exact Finset.univ.biUnion fun t : Fin m ↦
        ((D' t).filter fun s ↦ η ≤ ρ (φ (σ s (c t))) (s • φ (c t))).image fun s ↦ σ s (c t) :=
  rfl

/-- Every bad tile coordinate belongs to `hQ.coveredFinset`. -/
theorem badCoordFinset_subset_coveredFinset [SMul G X]
    (hQ : IsSoficQuasitiling E F δ σ idx c D') (ρ : X → X → ℝ) (φ : Fin d → X) (η : ℝ) :
    hQ.badCoordFinset ρ φ η ⊆ hQ.coveredFinset := by
  classical
  intro v hv
  rw [badCoordFinset_def] at hv
  rcases Finset.mem_biUnion.mp hv with ⟨t, _, himg⟩
  rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mp hs).1⟩

/-- If $v = \sigma(s)(c_t)$ ($s \in D'_t$) does not belong to `badCoordFinset ρ φ η`, then
$\rho(\varphi(v), s \cdot \varphi(c_t)) < \eta$. -/
theorem lt_of_notMem_badCoordFinset [SMul G X] (hQ : IsSoficQuasitiling E F δ σ idx c D')
    {ρ : X → X → ℝ} {φ : Fin d → X} {η : ℝ} {t : Fin m} {s : G} (hs : s ∈ D' t)
    (hnot : σ s (c t) ∉ hQ.badCoordFinset ρ φ η) :
    ρ (φ (σ s (c t))) (s • φ (c t)) < η := by
  classical
  by_contra hge; push Not at hge
  refine hnot ?_
  rw [badCoordFinset_def]
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, hge⟩)⟩

/-- **Backward Markov bad-coordinate bound**: if every shape `E r` is contained in `F`, `0 < d`,
`0 < η`, and `φ ∈ soficMapSet G ρ F τ σ`, then
`#(badCoordFinset ρ φ η) ≤ (∑ r, #(E r)) * (τ^2 / η^2) * d`. -/
theorem card_badCoordFinset_le [SMul G X] (hQ : IsSoficQuasitiling E F δ σ idx c D')
    (hEF : ∀ r : Fin k, E r ⊆ F) (hd : 0 < d) {ρ : X → X → ℝ} {τ η : ℝ}
    (hη : 0 < η) {φ : Fin d → X} (hφ : φ ∈ soficMapSet G ρ F τ σ) :
    ((hQ.badCoordFinset ρ φ η).card : ℝ) ≤
      (∑ r : Fin k, ((E r).card : ℝ)) * (τ ^ 2 / η ^ 2) * (d : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcard_sum : (hQ.badCoordFinset ρ φ η).card =
      ∑ t : Fin m, ((D' t).filter fun s ↦ η ≤ ρ (φ (σ s (c t))) (s • φ (c t))).card := by
    rw [badCoordFinset_def, Finset.card_biUnion fun t₁ _ t₂ _ hne ↦
      (hQ.2.2.2.2 hne).mono (Finset.image_subset_image (Finset.filter_subset _ _))
        (Finset.image_subset_image (Finset.filter_subset _ _))]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.card_image_of_injOn
      ((hQ.injOn_tile t).mono ((Finset.filter_subset _ _).trans (hQ.2.2.1 t)))
  have hstep1 : η ^ 2 * ((hQ.badCoordFinset ρ φ η).card : ℝ) ≤
      ∑ t : Fin m, ∑ s ∈ E (idx t), (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 := by
    rw [hcard_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    calc η ^ 2 * (((D' t).filter fun s ↦ η ≤ ρ (φ (σ s (c t))) (s • φ (c t))).card : ℝ)
        = ∑ _s ∈ (D' t).filter (fun s ↦ η ≤ ρ (φ (σ s (c t))) (s • φ (c t))), η ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ s ∈ (D' t).filter (fun s ↦ η ≤ ρ (φ (σ s (c t))) (s • φ (c t))),
            (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 := Finset.sum_le_sum fun s hs ↦
          pow_le_pow_left₀ hη.le (Finset.mem_filter.mp hs).2 2
      _ ≤ ∑ s ∈ E (idx t), (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (hQ.2.2.1 t)) fun _ _ _ ↦ sq_nonneg _
  have hstep2 : ∑ t : Fin m, ∑ s ∈ E (idx t), (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 =
      ∑ r : Fin k, ∑ s ∈ E r,
        ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ idx t = r),
          (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := idx)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ idx t = r),
        ∑ s ∈ E (idx t), (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 =
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ idx t = r),
        ∑ s ∈ E r, (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.sum_comm]
  have hstep3 : ∀ r : Fin k, ∀ s ∈ E r,
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ idx t = r),
        (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 ≤ (d : ℝ) * τ ^ 2 := by
    intro r s hs
    have hinj_c : Set.InjOn c (Finset.univ.filter fun t : Fin m ↦ idx t = r : Set (Fin m)) :=
      fun t₁ ht₁ t₂ ht₂ hc_eq ↦ hQ.2.1 <| Prod.ext
        (((Finset.mem_filter.mp ht₁).2).trans ((Finset.mem_filter.mp ht₂).2).symm) hc_eq
    have himg_sum : ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ idx t = r),
        (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2 =
      ∑ u ∈ (Finset.univ.filter fun t : Fin m ↦ idx t = r).image c,
        (ρ (φ (σ s u)) (s • φ u)) ^ 2 :=
      (Finset.sum_image (f := fun u : Fin d ↦ (ρ (φ (σ s u)) (s • φ u)) ^ 2)
        fun _ ht₁ _ ht₂ hc_eq ↦ hinj_c ht₁ ht₂ hc_eq).symm
    have hl2_le : prodDistL2 ρ (φ ∘ σ s) (fun u ↦ s • φ u) ≤ τ := hφ s (hEF r hs)
    have hsq_le : ∑ u : Fin d, (ρ (φ (σ s u)) (s • φ u)) ^ 2 ≤ (d : ℝ) * τ ^ 2 := by
      have hsq := pow_le_pow_left₀ (prodDistL2_nonneg ρ _ _) hl2_le 2
      rw [sq_prodDistL2] at hsq
      have hm := mul_le_mul_of_nonneg_left hsq hd_pos.le
      have hlhs : (d : ℝ) * (1 / (d : ℝ) * ∑ u : Fin d, (ρ (φ (σ s u)) (s • φ u)) ^ 2) =
          ∑ u : Fin d, (ρ (φ (σ s u)) (s • φ u)) ^ 2 := by field_simp [hd_pos.ne']
      exact hlhs ▸ hm
    exact himg_sum.trans_le ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hsq_le)
  have htot : η ^ 2 * ((hQ.badCoordFinset ρ φ η).card : ℝ) ≤
      (∑ r : Fin k, ((E r).card : ℝ)) * (d : ℝ) * τ ^ 2 := by
    refine hstep1.trans (hstep2.trans_le ?_)
    calc ∑ r : Fin k, ∑ s ∈ E r,
          ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ idx t = r),
            (ρ (φ (σ s (c t))) (s • φ (c t))) ^ 2
        ≤ ∑ r : Fin k, ∑ _s ∈ E r, (d : ℝ) * τ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ hstep3 r s hs
      _ = (∑ r : Fin k, ((E r).card : ℝ)) * (d : ℝ) * τ ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, mul_assoc]
  have hη_sq : 0 < η ^ 2 := sq_pos_of_pos hη
  rw [show (∑ r : Fin k, ((E r).card : ℝ)) * (τ ^ 2 / η ^ 2) * (d : ℝ) =
    ((∑ r : Fin k, ((E r).card : ℝ)) * (d : ℝ) * τ ^ 2) / η ^ 2 by ring, le_div_iff₀ hη_sq]
  linarith

end IsSoficQuasitiling

end QuasitilingBridges

end Dynamics
