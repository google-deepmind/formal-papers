module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Directed Norming Seminorms, Equinormedness, and Classical Relative Compactness Criteria

This module develops the Gulgowski–Kasprzak–Maćkowiak (GKM) equinormedness criterion for
precompactness in normed spaces equipped with a directed norming family of seminorms, together
with classical relative-compactness characterizations on `ℓ¹(ℕ, ℝ)`, `C₀(ℕ, ℝ)`, `ℓ^∞(K, ℝ)`,
and `K →ᵇ ℝ`.

## Main declarations

* **Directed norming seminorm systems and Cauchy extraction (`namespace Seminorm`)**:
  `Seminorm.IsNormingDirected`, `Seminorm.IsNormingDirected.norm_eq_ciSup`,
  `Seminorm.IsNormingDirected.exists_ge_finset`, `Seminorm.IsSeminormCauchySeq`,
  `Seminorm.HasBoundedCauchySubseq`, `Seminorm.hasBoundedCauchySubseq_of_countable`,
  `Seminorm.hasBoundedCauchySubseq_of_countable_finset_proj`, and
  `Seminorm.hasBoundedCauchySubseq_of_countable_finset_abs`.
* **Equinormedness and GKM precompactness (`namespace Seminorm`)**:
  `Seminorm.IsEquinormed`, `Seminorm.isEquinormed_empty`, `Seminorm.isEquinormed_singleton`,
  `Seminorm.IsEquinormed.mono`, `Seminorm.IsEquinormed.union`, `Seminorm.IsEquinormed.closure`,
  `Seminorm.isEquinormed_of_totallyBounded`,
  `Seminorm.totallyBounded_iff_isBounded_and_isEquinormed_sub`, and
  `Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub`.
* **Classical sequence and bounded-function relative-compactness criteria**:
  `lp.onePrefixSeminorm`, `lp.isCompact_closure_one_iff_uniform_tail`,
  `lp.isCompact_closure_one_iff_uniform_tail_subtype`,
  `ZeroAtInftyContinuousMap.prefixSeminorm`,
  `ZeroAtInftyContinuousMap.isCompact_closure_nat_iff_uniform_tail`,
  `lp.isCompact_closure_top_iff_finite_cover_osc`, `lp.isCompact_closure_top_nat_iff`, and
  `BoundedContinuousFunction.isCompact_closure_iff_open_cover_osc`.
* **Non-vacuity and sharpness witnesses**:
  `ZeroAtInftyContinuousMap.equinormedNotCompactSet` (`{e_0 + e_{n+1} | n : ℕ}` in `C₀(ℕ, ℝ)`),
  which is bounded and equinormed while `A - A` is not equinormed and `closure A` is not compact,
  together with positive and negative infinite witnesses
  (`ZeroAtInftyContinuousMap.geomDecaySet`, `lp.geomDecaySet`, `lp.unitSingleSet`).

## References

* Jacek Gulgowski, Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond*,
  arXiv:2610.09810 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Bornology
open scoped NNReal ENNReal Pointwise ZeroAtInfty BoundedContinuousFunction Topology

/-! ### Directed norming seminorms and GKM precompactness -/

namespace Seminorm

section DirectedNorming

variable {𝕜 E ι : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [SMul 𝕜 E]

/-- A family of seminorms `p : ι → Seminorm 𝕜 E` is *norming and directed* if `‖x‖` is the least
upper bound of `{p i x | i : ι}` for every `x : E`, and the family `p` is directed upward under the
pointwise order on seminorms. -/
def IsNormingDirected (p : ι → Seminorm 𝕜 E) : Prop :=
  (∀ x : E, IsLUB (Set.range fun i ↦ p i x) ‖x‖) ∧ Directed (· ≤ ·) p

/-- Definitional unfolding of `Seminorm.IsNormingDirected`. -/
theorem isNormingDirected_def (p : ι → Seminorm 𝕜 E) :
    IsNormingDirected p ↔
      (∀ x : E, IsLUB (Set.range fun i ↦ p i x) ‖x‖) ∧ Directed (· ≤ ·) p :=
  Iff.rfl

/-- Each norm value `‖x‖` is the least upper bound of `{p i x | i : ι}`. -/
theorem IsNormingDirected.isLUB_norm {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p) (x : E) :
    IsLUB (Set.range fun i ↦ p i x) ‖x‖ :=
  hp.1 x

/-- A norming directed seminorm family is directed upward under `≤`. -/
theorem IsNormingDirected.directed {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p) :
    Directed (· ≤ ·) p :=
  hp.2

/-- A norming directed seminorm family necessarily has a nonempty index type. -/
theorem IsNormingDirected.nonempty {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p) :
    Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hr : (Set.range fun i ↦ p i (0 : E)) = ∅ := Set.range_eq_empty _
  have h0 : IsLUB (∅ : Set ℝ) ‖(0 : E)‖ := hr ▸ hp.isLUB_norm 0
  have hle : ‖(0 : E)‖ ≤ (-1 : ℝ) := h0.2 (by simp)
  rw [norm_zero] at hle
  linarith

/-- Every seminorm in a norming directed family is bounded above by the ambient norm. -/
theorem IsNormingDirected.apply_le_norm {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p)
    (i : ι) (x : E) : p i x ≤ ‖x‖ :=
  (hp.isLUB_norm x).1 ⟨i, rfl⟩

/-- The range of a norming directed family evaluated at `x` is bounded above. -/
theorem IsNormingDirected.bddAbove_range {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p)
    (x : E) : BddAbove (Set.range fun i ↦ p i x) :=
  ⟨‖x‖, (hp.isLUB_norm x).1⟩

/-- The ambient norm equals the supremum `⨆ i, p i x`. -/
theorem IsNormingDirected.norm_eq_ciSup {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p)
    (x : E) : ‖x‖ = ⨆ i : ι, p i x := by
  have _ : Nonempty ι := hp.nonempty
  exact (hp.isLUB_norm x).iSup_eq.symm

/-- Every finite set of indices in a norming directed family is dominated by a single index. -/
theorem IsNormingDirected.exists_ge_finset {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p)
    (s : Finset ι) : ∃ k : ι, ∀ i ∈ s, p i ≤ p k := by
  have hne : Nonempty ι := hp.nonempty
  exact hp.directed.finset_le s

end DirectedNorming

section SeminormCauchy

variable {𝕜 E ι : Type*} [SeminormedRing 𝕜]

/-- A sequence `u : ℕ → E` is Cauchy with respect to a seminorm `q` if `q (u m - u n)` becomes
arbitrarily small for sufficiently large indices `m, n`. -/
def IsSeminormCauchySeq [AddGroup E] [SMul 𝕜 E] (q : Seminorm 𝕜 E) (u : ℕ → E) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, q (u m - u n) < ε

/-- Definitional unfolding of `Seminorm.IsSeminormCauchySeq`. -/
theorem isSeminormCauchySeq_def [AddGroup E] [SMul 𝕜 E] (q : Seminorm 𝕜 E) (u : ℕ → E) :
    IsSeminormCauchySeq q u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, q (u m - u n) < ε :=
  Iff.rfl

/-- Subsequence invariance of `IsSeminormCauchySeq`. -/
theorem IsSeminormCauchySeq.comp_strictMono [AddGroup E] [SMul 𝕜 E] {q : Seminorm 𝕜 E}
    {u : ℕ → E} (hu : IsSeminormCauchySeq q u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsSeminormCauchySeq q (u ∘ φ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  exact hN (φ m) (hm.trans (hφ.id_le m)) (φ n) (hn.trans (hφ.id_le n))

/-- Property (A4) of Gulgowski–Kasprzak–Maćkowiak: every bounded sequence in `E` admits a
subsequence that is Cauchy simultaneously for every seminorm `p i`. -/
def HasBoundedCauchySubseq [SeminormedAddCommGroup E] [SMul 𝕜 E]
    (p : ι → Seminorm 𝕜 E) : Prop :=
  ∀ u : ℕ → E, Bornology.IsBounded (Set.range u) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ι, IsSeminormCauchySeq (p i) (u ∘ φ)

/-- Definitional unfolding of `Seminorm.HasBoundedCauchySubseq`. -/
theorem hasBoundedCauchySubseq_def [SeminormedAddCommGroup E] [SMul 𝕜 E]
    (p : ι → Seminorm 𝕜 E) :
    HasBoundedCauchySubseq p ↔
      ∀ u : ℕ → E, Bornology.IsBounded (Set.range u) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ι, IsSeminormCauchySeq (p i) (u ∘ φ) :=
  Iff.rfl

private lemma exists_comp_strictMono_of_step
    (step : ℕ → {f : ℕ → ℕ // StrictMono f})
    (hstep : ∀ k, ∃ θ : ℕ → ℕ, StrictMono θ ∧ (step (k + 1)).val = (step k).val ∘ θ) :
    ∀ k m, k ≤ m → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (step m).val = (step k).val ∘ ψ := by
  intro k m hkm
  induction hkm with
  | refl => exact ⟨id, strictMono_id, rfl⟩
  | @step m _ ih =>
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ := ih
    obtain ⟨θ, hθ_mono, hθ_eq⟩ := hstep m
    exact ⟨ψ ∘ θ, hψ_mono.comp hθ_mono, by rw [hθ_eq, hψ_eq, Function.comp_assoc]⟩

/-- **Cantor diagonalization for countable seminorm families**: if `ι` is countable and each
individual seminorm `p i` extracts a Cauchy subsequence from any bounded sequence, then `p` admits
simultaneous bounded Cauchy subsequences (`HasBoundedCauchySubseq p`). -/
theorem hasBoundedCauchySubseq_of_countable [SeminormedAddCommGroup E] [SMul 𝕜 E]
    [Countable ι] {p : ι → Seminorm 𝕜 E}
    (hextr : ∀ (i : ι) (u : ℕ → E), Bornology.IsBounded (Set.range u) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSeminormCauchySeq (p i) (u ∘ φ)) :
    HasBoundedCauchySubseq p := by
  classical
  intro u hu
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, strictMono_id, fun i ↦ isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let step : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      let hsub : Bornology.IsBounded (Set.range (u ∘ prev.val)) :=
        hu.subset (Set.range_comp_subset_range prev.val u)
      let θ := Classical.choose (hextr (e k) (u ∘ prev.val) hsub)
      let hθ := Classical.choose_spec (hextr (e k) (u ∘ prev.val) hsub)
      ⟨prev.val ∘ θ, prev.property.comp hθ.1⟩
  have hstep_succ (k : ℕ) : ∃ θ : ℕ → ℕ, StrictMono θ ∧
      (step (k + 1)).val = (step k).val ∘ θ ∧
        IsSeminormCauchySeq (p (e k)) (u ∘ (step (k + 1)).val) := by
    let prev := step k
    let hsub : Bornology.IsBounded (Set.range (u ∘ prev.val)) :=
      hu.subset (Set.range_comp_subset_range prev.val u)
    let θ := Classical.choose (hextr (e k) (u ∘ prev.val) hsub)
    let hθ := Classical.choose_spec (hextr (e k) (u ∘ prev.val) hsub)
    exact ⟨θ, hθ.1, rfl, by simpa only [Function.comp_assoc] using hθ.2⟩
  have hfactor : ∀ k m, k ≤ m → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (step m).val = (step k).val ∘ ψ :=
    exists_comp_strictMono_of_step step fun k ↦
      let ⟨θ, hθ_mono, hθ_eq, _⟩ := hstep_succ k
      ⟨θ, hθ_mono, hθ_eq⟩
  let φ : ℕ → ℕ := fun n ↦ (step n).val n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨θ, hθ_mono, hθ_eq, _⟩ := hstep_succ n
    have hn_lt : n < θ (n + 1) := (hθ_mono.id_le n).trans_lt (hθ_mono (Nat.lt_succ_self n))
    change (step n).val n < (step (n + 1)).val (n + 1)
    rw [hθ_eq, Function.comp_apply]
    exact (step n).property hn_lt
  refine ⟨φ, hφ_mono, fun i ε hε ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he i
  obtain ⟨_, _, _, hcau⟩ := hstep_succ k
  obtain ⟨N₀, hN₀⟩ := hcau ε hε
  refine ⟨max N₀ (k + 1), fun m hm n hn ↦ ?_⟩
  obtain ⟨ψm, hψm_mono, hψm_eq⟩ := hfactor (k + 1) m ((le_max_right N₀ (k + 1)).trans hm)
  obtain ⟨ψn, hψn_mono, hψn_eq⟩ := hfactor (k + 1) n ((le_max_right N₀ (k + 1)).trans hn)
  have hm_ge : N₀ ≤ ψm m := (le_max_left N₀ (k + 1)).trans (hm.trans (hψm_mono.id_le m))
  have hn_ge : N₀ ≤ ψn n := (le_max_left N₀ (k + 1)).trans (hn.trans (hψn_mono.id_le n))
  change p (e k) (u ((step m).val m) - u ((step n).val n)) < ε
  rw [hψm_eq, hψn_eq, Function.comp_apply, Function.comp_apply]
  exact hN₀ (ψm m) hm_ge (ψn n) hn_ge

end SeminormCauchy

section DiagonalFinset

variable {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Countable ι]
  {p : ι → Seminorm ℝ E}

/-- **Countable finite-dimensional diagonal criterion**: if `ι` is countable and each seminorm
`p i` is bounded by a nonnegative multiple of the norm of a continuous linear map into `Fin N → ℝ`,
then `p` satisfies `HasBoundedCauchySubseq p` via Bolzano–Weierstrass on `Fin N → ℝ` and Cantor
diagonalization. -/
theorem hasBoundedCauchySubseq_of_countable_finset_proj
    (hproj : ∀ i : ι, ∃ (N : ℕ) (π : E →L[ℝ] (Fin N → ℝ)) (C : ℝ),
      0 ≤ C ∧ ∀ x : E, p i x ≤ C * ‖π x‖) :
    HasBoundedCauchySubseq p := by
  refine hasBoundedCauchySubseq_of_countable fun i u hu ↦ ?_
  obtain ⟨N, π, C, hC, hle⟩ := hproj i
  have hpi_bdd : Bornology.IsBounded (Set.range (π ∘ u)) := by
    rw [Set.range_comp]
    exact π.lipschitzWith.isBounded_image hu
  have hcomp : IsCompact (closure (Set.range (fun n ↦ π (u n)))) := hpi_bdd.isCompact_closure
  obtain ⟨y, -, φ, hφ_mono, hy⟩ := hcomp.isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  refine ⟨φ, hφ_mono, fun ε hε ↦ ?_⟩
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / (C + 1)) (div_pos hε hC1)
  refine ⟨M, fun m hm n hn ↦ ?_⟩
  have hdist : ‖π (u (φ m) - u (φ n))‖ < ε / (C + 1) := by
    rw [map_sub, ← dist_eq_norm]
    exact hM m hm n hn
  calc
    p i (u (φ m) - u (φ n)) ≤ C * ‖π (u (φ m) - u (φ n))‖ := hle _
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist.le hC
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hC1]
      nlinarith

/-- Corollary of `hasBoundedCauchySubseq_of_countable_finset_proj` for seminorms controlled by an
`ℓ¹`-sum of coordinates of a continuous linear map into `Fin N → ℝ`. -/
theorem hasBoundedCauchySubseq_of_countable_finset_abs
    (hproj : ∀ i : ι, ∃ (N : ℕ) (π : E →L[ℝ] (Fin N → ℝ)),
      ∀ x : E, p i x ≤ ∑ k : Fin N, |π x k|) :
    HasBoundedCauchySubseq p := by
  refine hasBoundedCauchySubseq_of_countable_finset_proj fun i ↦ ?_
  obtain ⟨N, π, hle⟩ := hproj i
  refine ⟨N, π, N, Nat.cast_nonneg N, fun x ↦ (hle x).trans ?_⟩
  calc
    ∑ k : Fin N, |π x k| ≤ ∑ _k : Fin N, ‖π x‖ :=
      Finset.sum_le_sum fun k _ ↦ norm_le_pi_norm (π x) k
    _ = (N : ℝ) * ‖π x‖ := by simp

end DiagonalFinset

section Equinormed

variable {𝕜 E ι : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [SMul 𝕜 E]

/-- A set `A : Set E` is *equinormed* with respect to `p : ι → Seminorm 𝕜 E` if for every `ε > 0`
there exists `k : ι` such that `‖x‖ ≤ ε + p k x` for all `x ∈ A`. -/
def IsEquinormed (p : ι → Seminorm 𝕜 E) (A : Set E) : Prop :=
  ∀ ε > 0, ∃ k : ι, ∀ x ∈ A, ‖x‖ ≤ ε + p k x

/-- Definitional unfolding of `Seminorm.IsEquinormed`. -/
theorem isEquinormed_def (p : ι → Seminorm 𝕜 E) (A : Set E) :
    IsEquinormed p A ↔ ∀ ε > 0, ∃ k : ι, ∀ x ∈ A, ‖x‖ ≤ ε + p k x :=
  Iff.rfl

/-- The empty set is always equinormed when the seminorm index set is nonempty. -/
@[simp]
theorem isEquinormed_empty [Nonempty ι] (p : ι → Seminorm 𝕜 E) :
    IsEquinormed p (∅ : Set E) := fun _ _ ↦
  ⟨Classical.arbitrary ι, fun _ hx ↦ hx.elim⟩

/-- Every singleton is equinormed with respect to a norming directed family of seminorms. -/
theorem isEquinormed_singleton {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p) (x : E) :
    IsEquinormed p ({x} : Set E) := by
  intro ε hε
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_isLUB_iff (hp.isLUB_norm x)).mp (sub_lt_self ‖x‖ hε)
  refine ⟨k, fun y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy]
  linarith

/-- Equinormedness is downward closed under set inclusion. -/
theorem IsEquinormed.mono {p : ι → Seminorm 𝕜 E} {A B : Set E} (hB : IsEquinormed p B)
    (hAB : A ⊆ B) : IsEquinormed p A := fun ε hε ↦ by
  obtain ⟨k, hk⟩ := hB ε hε
  exact ⟨k, fun x hx ↦ hk x (hAB hx)⟩

/-- Equinormedness is closed under binary union for a norming directed family. -/
theorem IsEquinormed.union {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p) {A B : Set E}
    (hA : IsEquinormed p A) (hB : IsEquinormed p B) : IsEquinormed p (A ∪ B) := by
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := hA ε hε
  obtain ⟨k₂, hk₂⟩ := hB ε hε
  obtain ⟨k, hk₁_le, hk₂_le⟩ := hp.directed k₁ k₂
  refine ⟨k, fun x hx ↦ ?_⟩
  rcases hx with hxA | hxB
  · linarith [hk₁ x hxA, hk₁_le x]
  · linarith [hk₂ x hxB, hk₂_le x]

/-- Equinormedness passes to the topological closure under a norming directed family. -/
theorem IsEquinormed.closure {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p) {A : Set E}
    (hA : IsEquinormed p A) : IsEquinormed p (closure A) := by
  intro ε hε
  obtain ⟨k, hk⟩ := hA (ε / 2) (half_pos hε)
  refine ⟨k, fun x hx ↦ ?_⟩
  obtain ⟨y, hyA, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 4) (by positivity)
  rw [dist_eq_norm] at hxy
  have hy_norm : ‖y‖ ≤ ε / 2 + p k y := hk y hyA
  have hpk_y : p k y ≤ p k x + ‖x - y‖ := by
    have htri : p k y ≤ p k x + p k (y - x) := by
      simpa only [add_sub_cancel] using map_add_le_add (p k) x (y - x)
    have hneg : p k (y - x) = p k (x - y) := by
      rw [← neg_sub x y, map_neg_eq_map]
    linarith [hp.apply_le_norm k (x - y)]
  have hx_le : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  linarith

/-- Every totally bounded subset of `E` is equinormed with respect to any norming directed family
of seminorms. -/
theorem isEquinormed_of_totallyBounded {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p)
    {A : Set E} (hA : TotallyBounded A) : IsEquinormed p A := by
  classical
  intro ε hε
  have hne : Nonempty ι := hp.nonempty
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp hA (ε / 3) (by positivity)
  have hchoose : ∀ s : E, ∃ k : ι, ‖s‖ - ε / 3 < p k s := fun s ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      (lt_isLUB_iff (hp.isLUB_norm s)).mp (sub_lt_self ‖s‖ (by positivity : 0 < ε / 3))
    exact ⟨k, hk⟩
  choose idx hidx using hchoose
  obtain ⟨k, hk⟩ := hp.exists_ge_finset (hS_fin.toFinset.image idx)
  refine ⟨k, fun x hx ↦ ?_⟩
  obtain ⟨s, hsS, hxs⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxs
  have hidx_k : p (idx s) s ≤ p k s :=
    hk (idx s) (Finset.mem_image_of_mem idx (hS_fin.mem_toFinset.mpr hsS)) s
  have hpk_s : p k s ≤ p k x + ‖x - s‖ := by
    have htri : p k s ≤ p k x + p k (s - x) := by
      simpa only [add_sub_cancel] using map_add_le_add (p k) x (s - x)
    have hneg : p k (s - x) = p k (x - s) := by
      rw [← neg_sub x s, map_neg_eq_map]
    linarith [hp.apply_le_norm k (x - s)]
  have hx_le : ‖x‖ ≤ ‖x - s‖ + ‖s‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - s) s
  linarith [hidx s]

private lemma totallyBounded_sub_self {A : Set E} (hA : TotallyBounded A) :
    TotallyBounded (A - A) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp hA (ε / 2) (half_pos hε)
  refine ⟨S - S, hS_fin.sub hS_fin, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.mp (hS_cov hy)
  refine Set.mem_iUnion₂.mpr ⟨s - t, Set.sub_mem_sub hs ht, ?_⟩
  rw [Metric.mem_ball] at hxs hyt ⊢
  exact (dist_sub_sub_le x y s t).trans_lt (by linarith)

/-- Under a norming directed seminorm family satisfying `HasBoundedCauchySubseq`, a subset `A ⊆ E`
is totally bounded if and only if `A` is bounded and `A - A` is equinormed. -/
theorem totallyBounded_iff_isBounded_and_isEquinormed_sub {p : ι → Seminorm 𝕜 E}
    (hp : IsNormingDirected p) (hc : HasBoundedCauchySubseq p) {A : Set E} :
    TotallyBounded A ↔ Bornology.IsBounded A ∧ IsEquinormed p (A - A) := by
  constructor
  · intro hA
    exact ⟨hA.isBounded, isEquinormed_of_totallyBounded hp (totallyBounded_sub_self hA)⟩
  · rintro ⟨hA_bdd, hA_equi⟩
    by_contra hnot
    obtain ⟨ε, hε, hcov⟩ := by
      simpa only [Metric.totallyBounded_iff, not_forall, not_exists, not_and] using hnot
    have hseq_step : ∀ t : Set E, t.Finite →
        ∃ c : E, c ∈ A ∧ ∀ y ∈ t, ε ≤ dist c y := by
      intro t ht
      by_contra hnone
      push Not at hnone
      refine hcov t ht fun x hx ↦ ?_
      obtain ⟨y, hy, hxy⟩ := hnone x hx
      exact Set.mem_iUnion₂.mpr ⟨y, hy, hxy⟩
    obtain ⟨u, hu⟩ := Set.seq_of_forall_finite_exists hseq_step
    have hu_mem : ∀ n : ℕ, u n ∈ A := fun n ↦ (hu n).1
    have hu_sep : ∀ m n : ℕ, m < n → ε ≤ ‖u n - u m‖ := fun m n hmn ↦ by
      rw [← dist_eq_norm]
      exact (hu n).2 (u m) ⟨m, hmn, rfl⟩
    have hu_bdd : Bornology.IsBounded (Set.range u) :=
      hA_bdd.subset (Set.range_subset_iff.mpr hu_mem)
    obtain ⟨φ, hφ_mono, hφ_cau⟩ := hc u hu_bdd
    obtain ⟨k, hk⟩ := hA_equi (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := hφ_cau k (ε / 2) (half_pos hε)
    have hdiff_mem : u (φ (N + 1)) - u (φ N) ∈ A - A :=
      Set.sub_mem_sub (hu_mem (φ (N + 1))) (hu_mem (φ N))
    have hnorm_ge : ε ≤ ‖u (φ (N + 1)) - u (φ N)‖ :=
      hu_sep (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N))
    have hnorm_le : ‖u (φ (N + 1)) - u (φ N)‖ ≤ ε / 2 + p k (u (φ (N + 1)) - u (φ N)) :=
      hk _ hdiff_mem
    have hpk_lt : p k (u (φ (N + 1)) - u (φ N)) < ε / 2 :=
      hN (N + 1) (Nat.le_succ N) N le_rfl
    linarith

/-- In a complete normed space (`[CompleteSpace E]`), relative compactness `IsCompact (closure A)`
is equivalent to boundedness of `A` together with equinormedness of `A - A`. -/
theorem isCompact_closure_iff_isBounded_and_isEquinormed_sub [CompleteSpace E]
    {p : ι → Seminorm 𝕜 E} (hp : IsNormingDirected p) (hc : HasBoundedCauchySubseq p)
    {A : Set E} :
    IsCompact (closure A) ↔ Bornology.IsBounded A ∧ IsEquinormed p (A - A) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨fun h ↦ (totallyBounded_iff_isBounded_and_isEquinormed_sub hp hc).mp
      (h.1.subset subset_closure),
    fun h ↦ ⟨((totallyBounded_iff_isBounded_and_isEquinormed_sub hp hc).mpr h).closure,
      isClosed_closure.isComplete⟩⟩

end Equinormed

end Seminorm

/-! ### Classical relative-compactness criterion on `ℓ¹(ℕ, ℝ)` -/

namespace lp

section L1Compactness

/-- The `n`-th coordinate prefix `ℓ¹`-seminorm `x ↦ ∑ k ∈ Finset.range (n + 1), |x k|` on
`lp (fun _ : ℕ ↦ ℝ) 1`. -/
noncomputable def onePrefixSeminorm (n : ℕ) : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  Seminorm.of (fun x ↦ ∑ k ∈ Finset.range (n + 1), |(x : ℕ → ℝ) k|)
    (fun x y ↦ by
      calc
        ∑ k ∈ Finset.range (n + 1), |((x + y : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) k|
            ≤ ∑ k ∈ Finset.range (n + 1), (|(x : ℕ → ℝ) k| + |(y : ℕ → ℝ) k|) :=
          Finset.sum_le_sum fun k _ ↦ abs_add_le _ _
        _ = (∑ k ∈ Finset.range (n + 1), |(x : ℕ → ℝ) k|) +
            (∑ k ∈ Finset.range (n + 1), |(y : ℕ → ℝ) k|) := Finset.sum_add_distrib)
    (fun a x ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
        Finset.mul_sum])

/-- Evaluation formula for `lp.onePrefixSeminorm`. -/
@[simp]
theorem onePrefixSeminorm_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    onePrefixSeminorm n x = ∑ k ∈ Finset.range (n + 1), |(x : ℕ → ℝ) k| :=
  rfl

private lemma summable_abs_one (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun k : ℕ ↦ |(x : ℕ → ℝ) k|) := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

private lemma norm_one_eq_tsum_abs (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖x‖ = ∑' k : ℕ, |(x : ℕ → ℝ) k| := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] using
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x

/-- Exact prefix-plus-tail decomposition of the `ℓ¹(ℕ, ℝ)` norm. -/
theorem norm_eq_onePrefixSeminorm_add_tsum (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖x‖ = onePrefixSeminorm N x + ∑' k : ℕ, |(x : ℕ → ℝ) (N + 1 + k)| := by
  rw [norm_one_eq_tsum_abs, onePrefixSeminorm_apply,
    ← (summable_abs_one x).sum_add_tsum_nat_add (N + 1)]
  congr 1
  exact tsum_congr fun k ↦ by rw [add_comm k (N + 1)]

/-- The prefix seminorms `lp.onePrefixSeminorm` form a norming directed family on `ℓ¹(ℕ, ℝ)`. -/
theorem isNormingDirected_onePrefixSeminorm :
    Seminorm.IsNormingDirected (onePrefixSeminorm : ℕ → Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hmono : Monotone (fun n ↦ onePrefixSeminorm n x) := fun m n hmn ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
        fun _ _ _ ↦ abs_nonneg _
    have htend : Tendsto (fun n ↦ onePrefixSeminorm n x) atTop (𝓝 ‖x‖) := by
      rw [norm_one_eq_tsum_abs]
      exact ((summable_abs_one x).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact isLUB_of_tendsto_atTop hmono htend
  · refine Monotone.directed_le fun m n hmn x ↦ ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
      fun _ _ _ ↦ abs_nonneg _

/-- The prefix seminorms `lp.onePrefixSeminorm` satisfy `HasBoundedCauchySubseq`. -/
theorem hasBoundedCauchySubseq_onePrefixSeminorm :
    Seminorm.HasBoundedCauchySubseq
      (onePrefixSeminorm : ℕ → Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  refine Seminorm.hasBoundedCauchySubseq_of_countable_finset_abs fun n ↦ ?_
  let πL : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun x k := (x : ℕ → ℝ) k.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let π : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.mkContinuous πL 1 fun x ↦ by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k ↦ ?_
      change |(x : ℕ → ℝ) k.val| ≤ ‖x‖
      simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) x k.val
  refine ⟨n + 1, π, fun x ↦ ?_⟩
  rw [onePrefixSeminorm_apply, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- On `ℓ¹(ℕ, ℝ)`, equinormedness with respect to `lp.onePrefixSeminorm` is equivalent to uniform
smallness of the `ℓ¹`-tails. -/
theorem isEquinormed_onePrefixSeminorm_iff_uniform_tail {A : Set (lp (fun _ : ℕ ↦ ℝ) 1)} :
    Seminorm.IsEquinormed onePrefixSeminorm A ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∑' k : ℕ, |(x : ℕ → ℝ) (N + 1 + k)| < ε := by
  constructor
  · intro hA ε hε
    obtain ⟨N, hN⟩ := hA (ε / 2) (half_pos hε)
    refine ⟨N, fun x hx ↦ ?_⟩
    have hle : ‖x‖ ≤ ε / 2 + onePrefixSeminorm N x := hN x hx
    rw [norm_eq_onePrefixSeminorm_add_tsum N x] at hle
    linarith
  · intro hA ε hε
    obtain ⟨N, hN⟩ := hA ε hε
    refine ⟨N, fun x hx ↦ ?_⟩
    rw [norm_eq_onePrefixSeminorm_add_tsum N x]
    linarith [hN x hx]

/-- **Relative compactness in `ℓ¹(ℕ, ℝ)`**: a bounded subset `A` has compact closure if and only if
its `ℓ¹`-tails vanish uniformly across `A`. -/
theorem isCompact_closure_one_iff_uniform_tail {A : Set (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∑' k : ℕ, |(x : ℕ → ℝ) (N + 1 + k)| < ε := by
  rw [Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
    isNormingDirected_onePrefixSeminorm hasBoundedCauchySubseq_onePrefixSeminorm]
  constructor
  · rintro ⟨-, hAA⟩ ε hε
    obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp
      ((Seminorm.totallyBounded_iff_isBounded_and_isEquinormed_sub
        isNormingDirected_onePrefixSeminorm hasBoundedCauchySubseq_onePrefixSeminorm).mpr
        ⟨hA, hAA⟩) (ε / 2) (half_pos hε)
    have hS_tail : ∀ s ∈ S, ∃ M : ℕ, ∑' k : ℕ, |(s : ℕ → ℝ) (M + 1 + k)| < ε / 2 := by
      intro s _
      have htend := tendsto_sum_nat_add (fun k ↦ |(s : ℕ → ℝ) k|)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
      refine ⟨M, ?_⟩
      have hsumM : Summable fun k : ℕ ↦ |(s : ℕ → ℝ) (k + M)| :=
        (summable_abs_one s).comp_injective (add_left_injective M)
      have hle : ∑' k : ℕ, |(s : ℕ → ℝ) (M + 1 + k)| ≤ ∑' k : ℕ, |(s : ℕ → ℝ) (k + M)| := by
        calc
          ∑' k : ℕ, |(s : ℕ → ℝ) (M + 1 + k)|
              = ∑' k : ℕ, |(s : ℕ → ℝ) ((k + 1) + M)| :=
                tsum_congr fun k ↦ by rw [show M + 1 + k = k + 1 + M by omega]
          _ ≤ |(s : ℕ → ℝ) (0 + M)| + ∑' k : ℕ, |(s : ℕ → ℝ) ((k + 1) + M)| :=
            le_add_of_nonneg_left (abs_nonneg _)
          _ = ∑' k : ℕ, |(s : ℕ → ℝ) (k + M)| :=
            (Summable.tsum_eq_zero_add (f := fun k ↦ |(s : ℕ → ℝ) (k + M)|) hsumM).symm
      have hdist := hM M le_rfl
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
        at hdist
      exact hle.trans_lt hdist
    choose M hM using fun s : S ↦ hS_tail s.val s.property
    have hS_fintype : Fintype S := hS_fin.fintype
    let N : ℕ := (Finset.univ : Finset S).sup M
    refine ⟨N, fun x hx ↦ ?_⟩
    obtain ⟨s, hsS, hxs⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
    rw [Metric.mem_ball, dist_eq_norm] at hxs
    have htail_xs : ∑' k : ℕ, |((x - s : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) (N + 1 + k)| ≤
        ‖x - s‖ := by
      have h0 : 0 ≤ onePrefixSeminorm N (x - s) := by
        rw [onePrefixSeminorm_apply]
        exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [norm_eq_onePrefixSeminorm_add_tsum N (x - s)]
    have htail_s : ∑' k : ℕ, |(s : ℕ → ℝ) (N + 1 + k)| ≤
        ∑' k : ℕ, |(s : ℕ → ℝ) (M ⟨s, hsS⟩ + 1 + k)| := by
      have hMN : M ⟨s, hsS⟩ ≤ N := Finset.le_sup (Finset.mem_univ (⟨s, hsS⟩ : S))
      have hle_pre : onePrefixSeminorm (M ⟨s, hsS⟩) s ≤ onePrefixSeminorm N s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hMN 1))
          fun _ _ _ ↦ abs_nonneg _
      linarith [norm_eq_onePrefixSeminorm_add_tsum (M ⟨s, hsS⟩) s,
        norm_eq_onePrefixSeminorm_add_tsum N s]
    have hsum_xs : Summable fun k : ℕ ↦ |((x - s : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) (N + 1 + k)| :=
      (summable_abs_one (x - s)).comp_injective (add_right_injective (N + 1))
    have hsum_s : Summable fun k : ℕ ↦ |(s : ℕ → ℝ) (N + 1 + k)| :=
      (summable_abs_one s).comp_injective (add_right_injective (N + 1))
    have htail_x : ∑' k : ℕ, |(x : ℕ → ℝ) (N + 1 + k)| ≤
        (∑' k : ℕ, |((x - s : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) (N + 1 + k)|) +
          ∑' k : ℕ, |(s : ℕ → ℝ) (N + 1 + k)| := by
      rw [← hsum_xs.tsum_add hsum_s]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((summable_abs_one x).comp_injective (add_right_injective (N + 1))) (hsum_xs.add hsum_s)
      simpa only [FunLike.coe_sub, Pi.sub_apply, sub_add_cancel] using
        abs_add_le ((x : ℕ → ℝ) (N + 1 + k) - (s : ℕ → ℝ) (N + 1 + k)) ((s : ℕ → ℝ) (N + 1 + k))
    exact htail_x.trans_lt (by linarith [hM ⟨s, hsS⟩])
  · intro htail
    refine ⟨hA, isEquinormed_onePrefixSeminorm_iff_uniform_tail.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
    refine ⟨N, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hsum_x : Summable fun k : ℕ ↦ |(x : ℕ → ℝ) (N + 1 + k)| :=
      (summable_abs_one x).comp_injective (add_right_injective (N + 1))
    have hsum_y : Summable fun k : ℕ ↦ |(y : ℕ → ℝ) (N + 1 + k)| :=
      (summable_abs_one y).comp_injective (add_right_injective (N + 1))
    have hle : ∑' k : ℕ, |((x - y : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) (N + 1 + k)| ≤
        (∑' k : ℕ, |(x : ℕ → ℝ) (N + 1 + k)|) + ∑' k : ℕ, |(y : ℕ → ℝ) (N + 1 + k)| := by
      rw [← hsum_x.tsum_add hsum_y]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((summable_abs_one (x - y)).comp_injective (add_right_injective (N + 1)))
        (hsum_x.add hsum_y)
      exact abs_sub_le ((x : ℕ → ℝ) (N + 1 + k)) 0 ((y : ℕ → ℝ) (N + 1 + k)) |>.trans_eq
        (by simp)
    exact hle.trans_lt (by linarith [hN x hx, hN y hy])

private lemma tsum_subtype_ge_eq_tsum_add (f : ℕ → ℝ) (M : ℕ) :
    ∑' n : {n : ℕ // M ≤ n}, f n.val = ∑' k : ℕ, f (M + k) := by
  let e : ℕ ≃ {n : ℕ // M ≤ n} :=
    { toFun k := ⟨M + k, Nat.le_add_right M k⟩
      invFun n := n.val - M
      left_inv k := Nat.add_sub_cancel_left M k
      right_inv n := Subtype.ext (Nat.add_sub_of_le n.property) }
  exact (e.tsum_eq fun n ↦ f n.val).symm

/-- Subtype-indexed tail variant of `lp.isCompact_closure_one_iff_uniform_tail`. -/
theorem isCompact_closure_one_iff_uniform_tail_subtype {A : Set (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∑' n : {n : ℕ // N + 1 ≤ n}, |(x : ℕ → ℝ) n| < ε := by
  rw [isCompact_closure_one_iff_uniform_tail hA]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ forall₂_congr fun x _ ↦ ?_
  rw [tsum_subtype_ge_eq_tsum_add (fun n ↦ |(x : ℕ → ℝ) n|) (N + 1)]

end L1Compactness

end lp

/-! ### Classical relative-compactness criterion on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

section C0Compactness

/-- The `N`-th finite-coordinate prefix sup seminorm `x ↦ ‖fun k : Fin (N + 1) ↦ x k‖` on
`C₀(ℕ, ℝ)`. -/
def prefixSeminorm (N : ℕ) : Seminorm ℝ C₀(ℕ, ℝ) :=
  Seminorm.of (fun x : C₀(ℕ, ℝ) ↦ ‖fun k : Fin (N + 1) ↦ x k.val‖)
    (fun x y ↦ by
      have heq : (fun k : Fin (N + 1) ↦ (x + y) k.val) =
          (fun k : Fin (N + 1) ↦ x k.val) + (fun k : Fin (N + 1) ↦ y k.val) := rfl
      rw [heq]
      exact norm_add_le _ _)
    (fun a x ↦ by
      have heq : (fun k : Fin (N + 1) ↦ (a • x) k.val) = a • (fun k : Fin (N + 1) ↦ x k.val) := rfl
      rw [heq, norm_smul])

/-- Evaluation formula for `ZeroAtInftyContinuousMap.prefixSeminorm`. -/
@[simp]
theorem prefixSeminorm_apply (N : ℕ) (x : C₀(ℕ, ℝ)) :
    prefixSeminorm N x = ‖fun k : Fin (N + 1) ↦ x k.val‖ :=
  rfl

/-- Every coordinate `k ≤ N` has absolute value bounded by `prefixSeminorm N x`. -/
theorem coe_le_prefixSeminorm (x : C₀(ℕ, ℝ)) {N k : ℕ} (hk : k ≤ N) :
    |x k| ≤ prefixSeminorm N x := by
  simpa only [prefixSeminorm_apply, Real.norm_eq_abs] using
    norm_le_pi_norm (fun j : Fin (N + 1) ↦ x j.val) ⟨k, Nat.lt_succ_of_le hk⟩

/-- Characterization of `prefixSeminorm N x ≤ C` for `0 ≤ C`. -/
theorem prefixSeminorm_le_iff {N : ℕ} {x : C₀(ℕ, ℝ)} {C : ℝ} (hC : 0 ≤ C) :
    prefixSeminorm N x ≤ C ↔ ∀ k ≤ N, |x k| ≤ C := by
  rw [prefixSeminorm_apply, pi_norm_le_iff_of_nonneg hC]
  refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
  · simpa only [Real.norm_eq_abs] using h ⟨k, Nat.lt_succ_of_le hk⟩
  · simpa only [Real.norm_eq_abs] using h k.val (Nat.lt_succ_iff.mp k.isLt)

/-- The prefix seminorms `prefixSeminorm` form a norming directed family on `C₀(ℕ, ℝ)`. -/
theorem isNormingDirected_prefixSeminorm :
    Seminorm.IsNormingDirected (prefixSeminorm : ℕ → Seminorm ℝ C₀(ℕ, ℝ)) := by
  refine ⟨fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨N, rfl⟩
    refine (prefixSeminorm_le_iff (norm_nonneg x)).mpr fun k _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_coe_le_norm x k
  · intro b hb
    have h0 : 0 ≤ b := (abs_nonneg (x 0)).trans ((coe_le_prefixSeminorm x (le_refl 0)).trans
      (hb ⟨0, rfl⟩))
    refine (norm_le h0).mpr fun n ↦ ?_
    simpa only [Real.norm_eq_abs] using (coe_le_prefixSeminorm x (le_refl n)).trans (hb ⟨n, rfl⟩)
  · refine Monotone.directed_le fun m n hmn x ↦ ?_
    exact (prefixSeminorm_le_iff (apply_nonneg _ _)).mpr fun k hk ↦
      coe_le_prefixSeminorm x (hk.trans hmn)

/-- The prefix seminorms `prefixSeminorm` satisfy `HasBoundedCauchySubseq`. -/
theorem hasBoundedCauchySubseq_prefixSeminorm :
    Seminorm.HasBoundedCauchySubseq (prefixSeminorm : ℕ → Seminorm ℝ C₀(ℕ, ℝ)) := by
  refine Seminorm.hasBoundedCauchySubseq_of_countable_finset_proj fun N ↦ ?_
  let πL : C₀(ℕ, ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun x k := x k.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let π : C₀(ℕ, ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
    LinearMap.mkContinuous πL 1 fun x ↦ by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k ↦ ?_
      change |x k.val| ≤ ‖x‖
      simpa only [Real.norm_eq_abs] using norm_coe_le_norm x k.val
  refine ⟨N + 1, π, 1, zero_le_one, fun x ↦ ?_⟩
  rw [one_mul]
  exact le_rfl

/-- **Relative compactness in `C₀(ℕ, ℝ)`**: a bounded subset `A` has compact closure if and only if
its coordinate tails tend to `0` uniformly across `A`. -/
theorem isCompact_closure_nat_iff_uniform_tail {A : Set C₀(ℕ, ℝ)} (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n ≥ N + 1, |x n| < ε := by
  rw [Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
    isNormingDirected_prefixSeminorm hasBoundedCauchySubseq_prefixSeminorm]
  constructor
  · rintro ⟨-, hAA⟩ ε hε
    obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp
      ((Seminorm.totallyBounded_iff_isBounded_and_isEquinormed_sub
        isNormingDirected_prefixSeminorm hasBoundedCauchySubseq_prefixSeminorm).mpr
        ⟨hA, hAA⟩) (ε / 2) (half_pos hε)
    have hS_tail : ∀ s ∈ S, ∃ M : ℕ, ∀ n ≥ M + 1, |s n| < ε / 2 := by
      intro s _
      have htend : Tendsto (fun n : ℕ ↦ s n) atTop (𝓝 0) := by
        rw [← Nat.cofinite_eq_atTop]
        exact s.tendsto_cofinite
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
      refine ⟨M, fun n hn ↦ ?_⟩
      simpa only [Real.dist_eq, sub_zero] using hM n (by omega)
    choose M hM using fun s : S ↦ hS_tail s.val s.property
    have hS_fintype : Fintype S := hS_fin.fintype
    refine ⟨(Finset.univ : Finset S).sup M, fun x hx n hn ↦ ?_⟩
    obtain ⟨s, hsS, hxs⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
    rw [Metric.mem_ball, dist_eq_norm] at hxs
    have hdiff : |x n - s n| < ε / 2 := by
      simpa only [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] using
        (norm_coe_le_norm (x - s) n).trans_lt hxs
    have hMN : M ⟨s, hsS⟩ + 1 ≤ n :=
      (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ (⟨s, hsS⟩ : S))) 1).trans hn
    have hs_tail : |s n| < ε / 2 := hM ⟨s, hsS⟩ n hMN
    calc
      |x n| = |(x n - s n) + s n| := by ring_nf
      _ ≤ |x n - s n| + |s n| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hs_tail
      _ = ε := add_halves ε
  · intro htail
    refine ⟨hA, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
    refine ⟨N, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine (norm_le (add_nonneg hε.le (apply_nonneg _ _))).mpr fun n ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hn : n ≤ N
    · exact (coe_le_prefixSeminorm (x - y) hn).trans (le_add_of_nonneg_left hε.le)
    · have hge : N + 1 ≤ n := by omega
      have hxy : |(x - y) n| ≤ |x n| + |y n| := by
        simpa only [FunLike.coe_sub, Pi.sub_apply] using abs_sub (x n) (y n)
      have hlt : |(x - y) n| < ε := hxy.trans_lt (by linarith [hN x hx n hge, hN y hy n hge])
      exact hlt.le.trans (le_add_of_nonneg_right (apply_nonneg _ _))

end C0Compactness

end ZeroAtInftyContinuousMap

/-! ### Classical relative-compactness criteria on `ℓ^∞(K, ℝ)` and `BC(K)` -/

section BoundedFunctionCompactness

private lemma exists_preimage_ball_cover_osc_of_totallyBounded {K F : Type*}
    [NormedAddCommGroup F] (ev : F → K → ℝ)
    (hcoe_le : ∀ (f : F) (x : K), |ev f x| ≤ ‖f‖)
    (hsub : ∀ (f g : F) (x : K), ev (f - g) x = ev f x - ev g x)
    {B : Set F} (hB : TotallyBounded B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (U : Fin N → Set K),
      (∀ i, U i = Set.univ ∨
        ∃ (S : Set F) (_ : Fintype S) (c : S → ℝ),
          (fun ξ : K ↦ fun g : S ↦ ev g.val ξ) ⁻¹' Metric.ball c (ε / 4) = U i) ∧
      (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ f ∈ B, |ev f ξ - ev f η| < ε := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ Or.inl rfl, Set.iUnion_const Set.univ,
      fun _ _ _ _ _ _ hf ↦ hf.elim⟩
  obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp hB (ε / 4) (by positivity)
  have hS_fintype : Fintype S := hS_fin.fintype
  let Mnn : ℝ≥0 := (Finset.univ : Finset S).sup fun g : S ↦ ‖g.val‖₊
  have hM_le : ∀ g : S, ‖g.val‖ ≤ (Mnn : ℝ) := fun g ↦
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun g : S ↦ ‖g.val‖₊) (Finset.mem_univ g))
  let Φ : K → (S → ℝ) := fun ξ g ↦ ev g.val ξ
  have hΦ_mem : ∀ ξ : K, Φ ξ ∈ Metric.closedBall (0 : S → ℝ) (Mnn : ℝ) := fun ξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg Mnn.val_nonneg).mpr fun g ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hcoe_le g.val ξ).trans (hM_le g)
  obtain ⟨T, hT_fin, hT_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : S → ℝ) (Mnn : ℝ)).totallyBounded
      (ε / 4) (by positivity)
  let N : ℕ := Nat.card T
  let e : Fin N ≃ T := hT_fin.equivFin.symm
  let U : Fin N → Set K := fun i ↦ Φ ⁻¹' Metric.ball (e i : S → ℝ) (ε / 4)
  refine ⟨N, U, fun i ↦ Or.inr ⟨S, hS_fintype, (e i : S → ℝ), rfl⟩, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun ξ ↦ ?_
    obtain ⟨c, hcT, hξc⟩ := Set.mem_iUnion₂.mp (hT_cov (hΦ_mem ξ))
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨c, hcT⟩, ?_⟩
    change Φ ξ ∈ Metric.ball (e (e.symm ⟨c, hcT⟩) : S → ℝ) (ε / 4)
    simpa only [Equiv.apply_symm_apply] using hξc
  · intro i ξ hξ η hη f hf
    obtain ⟨g, hgS, hfg⟩ := Set.mem_iUnion₂.mp (hS_cov hf)
    rw [Metric.mem_ball, dist_eq_norm] at hfg
    have hfg_ξ : |ev f ξ - ev g ξ| < ε / 4 := by
      simpa only [hsub f g ξ] using (hcoe_le (f - g) ξ).trans_lt hfg
    have hfg_η : |ev f η - ev g η| < ε / 4 := by
      simpa only [hsub f g η] using (hcoe_le (f - g) η).trans_lt hfg
    have hξc : |ev g ξ - (e i : S → ℝ) ⟨g, hgS⟩| < ε / 4 := by
      have hball : dist (Φ ξ) (e i : S → ℝ) < ε / 4 := Metric.mem_ball.mp hξ
      exact (dist_le_pi_dist (Φ ξ) (e i : S → ℝ) ⟨g, hgS⟩).trans_lt hball
    have hηc : |ev g η - (e i : S → ℝ) ⟨g, hgS⟩| < ε / 4 := by
      have hball : dist (Φ η) (e i : S → ℝ) < ε / 4 := Metric.mem_ball.mp hη
      exact (dist_le_pi_dist (Φ η) (e i : S → ℝ) ⟨g, hgS⟩).trans_lt hball
    calc
      |ev f ξ - ev f η|
          = |(ev f ξ - ev g ξ) + (ev g ξ - (e i : S → ℝ) ⟨g, hgS⟩) +
              (((e i : S → ℝ) ⟨g, hgS⟩ - ev g η) + (ev g η - ev f η))| := by ring_nf
      _ ≤ |ev f ξ - ev g ξ| + |ev g ξ - (e i : S → ℝ) ⟨g, hgS⟩| +
            (|(e i : S → ℝ) ⟨g, hgS⟩ - ev g η| + |ev g η - ev f η|) := by
          grw [abs_add_le, abs_add_le, abs_add_le]
      _ < ε / 4 + ε / 4 + (ε / 4 + ε / 4) := by
          rw [abs_sub_comm ((e i : S → ℝ) ⟨g, hgS⟩) (ev g η), abs_sub_comm (ev g η) (ev f η)]
          exact add_lt_add (add_lt_add hfg_ξ hξc) (add_lt_add hηc hfg_η)
      _ = ε := by ring

private lemma totallyBounded_of_pointwise_bdd_and_finite_cover_osc {K F : Type*}
    [NormedAddCommGroup F] (ev : F → K → ℝ)
    (hnorm_le : ∀ {f : F} {C : ℝ}, 0 ≤ C → (∀ x : K, |ev f x| ≤ C) → ‖f‖ ≤ C)
    (hsub : ∀ (f g : F) (x : K), ev (f - g) x = ev f x - ev g x)
    {B : Set F}
    (hbdd : ∀ η : K, Bornology.IsBounded ((fun f : F ↦ ev f η) '' B))
    (hcov : ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set K), (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ f ∈ B, |ev f ξ - ev f η| < ε) :
    TotallyBounded B := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact totallyBounded_empty
  rcases isEmpty_or_nonempty K with hK | ⟨k₀⟩
  · refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ⟨{f₀}, Set.finite_singleton f₀, fun f _ ↦ ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨f₀, Set.mem_singleton f₀, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hnorm_le (f := f - f₀) le_rfl fun x ↦ isEmptyElim x).trans_lt hε
  refine Metric.totallyBounded_of_finite_discretization fun ε hε ↦ ?_
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  obtain ⟨N, U, hU_cov, hU_osc⟩ := hcov δ hδ
  let J := {i : Fin N // (U i).Nonempty}
  choose rep hrep using fun i : J ↦ i.property
  have hR_exists : ∀ i : J, ∃ R : ℝ≥0, ∀ f ∈ B, |ev f (rep i)| ≤ (R : ℝ) := by
    intro i
    obtain ⟨R, hR⟩ := (hbdd (rep i)).subset_closedBall 0
    refine ⟨⟨max R 0, le_max_right R 0⟩, fun f hf ↦ ?_⟩
    have hmem := hR ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R 0)
  choose R hR_le using hR_exists
  let Rmax : ℝ := ((Finset.univ : Finset J).sup R : ℝ≥0)
  have hRmax : ∀ (i : J) (f : F), f ∈ B → ev f (rep i) ∈ Set.Icc (-Rmax) Rmax := by
    intro i f hf
    have hi : (R i : ℝ) ≤ Rmax := NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))
    exact abs_le.mp ((hR_le i f hf).trans hi)
  obtain ⟨T, hT_fin, hT_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_Icc (a := -Rmax) (b := Rmax)).totallyBounded δ hδ
  have hT_fintype : Fintype T := hT_fin.fintype
  have happrox : ∀ (f : B) (i : J), ∃ t : T, |ev f.val (rep i) - (t : ℝ)| < δ := by
    intro f i
    obtain ⟨t, ht, hft⟩ := Set.mem_iUnion₂.mp (hT_cov (hRmax i f.val f.property))
    rw [Metric.mem_ball, Real.dist_eq] at hft
    exact ⟨⟨t, ht⟩, hft⟩
  choose approx happrox_lt using happrox
  refine ⟨ULift (J → T), inferInstance, fun f ↦ ULift.up (approx f), fun f g hfg ↦ ?_⟩
  have hfg_eq : approx f = approx g := congrArg ULift.down hfg
  rw [dist_eq_norm]
  have hle : ‖(f : F) - g‖ ≤ 4 * δ := by
    refine hnorm_le (by positivity) fun x ↦ ?_
    rw [hsub]
    have hx_cov : x ∈ ⋃ i : Fin N, U i := hU_cov.symm ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_cov
    let i' : J := ⟨i, ⟨x, hxi⟩⟩
    have h1 : |ev f.val x - ev f.val (rep i')| < δ :=
      hU_osc i x hxi (rep i') (hrep i') f.val f.property
    have h2 : |ev f.val (rep i') - (approx f i' : ℝ)| < δ := happrox_lt f i'
    have h3 : |(approx g i' : ℝ) - ev g.val (rep i')| < δ := by
      rw [abs_sub_comm]; exact happrox_lt g i'
    have h4 : |ev g.val (rep i') - ev g.val x| < δ :=
      hU_osc i (rep i') (hrep i') x hxi g.val g.property
    have heq : (approx f i' : ℝ) = (approx g i' : ℝ) :=
      congrArg Subtype.val (congrFun hfg_eq i')
    have hlt : |ev f.val x - ev g.val x| < 4 * δ := calc
      |ev f.val x - ev g.val x|
          = |(ev f.val x - ev f.val (rep i')) + (ev f.val (rep i') - (approx f i' : ℝ)) +
              (((approx g i' : ℝ) - ev g.val (rep i')) + (ev g.val (rep i') - ev g.val x))| := by
            rw [heq]; ring_nf
      _ ≤ |ev f.val x - ev f.val (rep i')| + |ev f.val (rep i') - (approx f i' : ℝ)| +
            (|(approx g i' : ℝ) - ev g.val (rep i')| + |ev g.val (rep i') - ev g.val x|) := by
          grw [abs_add_le, abs_add_le, abs_add_le]
      _ < δ + δ + (δ + δ) := add_lt_add (add_lt_add h1 h2) (add_lt_add h3 h4)
      _ = 4 * δ := by ring
    exact hlt.le
  exact hle.trans_lt (by dsimp only [δ]; linarith)

end BoundedFunctionCompactness

namespace lp

section LInftyCompactness

/-- **Relative compactness in `ℓ^∞(K, ℝ)` ($B(K)$)**: for any index type `K`, a subset `B` has
compact closure if and only if `B` is pointwise bounded at every `η : K` and admits for every
`ε > 0` a finite cover `U : Fin N → Set K` of `Set.univ` on each piece of which every `f ∈ B` has
oscillation strictly less than `ε`. -/
theorem isCompact_closure_top_iff_finite_cover_osc {K : Type*}
    {B : Set (lp (fun _ : K ↦ ℝ) ∞)} :
    IsCompact (closure B) ↔
      (∀ η : K, Bornology.IsBounded ((fun f : lp (fun _ : K ↦ ℝ) ∞ ↦ (f : K → ℝ) η) '' B)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set K), (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ f ∈ B, |f ξ - f η| < ε := by
  constructor
  · intro hcomp
    have htb : TotallyBounded B := hcomp.totallyBounded.subset subset_closure
    refine ⟨fun η ↦ (lp.lipschitzWith_one_eval ∞ η).isBounded_image htb.isBounded, fun ε hε ↦ ?_⟩
    obtain ⟨N, U, -, hcov, hosc⟩ := exists_preimage_ball_cover_osc_of_totallyBounded
      (fun f : lp (fun _ : K ↦ ℝ) ∞ ↦ (f : K → ℝ))
      (fun f x ↦ by
        simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
      (fun _ _ _ ↦ rfl) htb hε
    exact ⟨N, U, hcov, hosc⟩
  · rintro ⟨hbdd, hcov⟩
    have htb : TotallyBounded B := totallyBounded_of_pointwise_bdd_and_finite_cover_osc
      (fun f : lp (fun _ : K ↦ ℝ) ∞ ↦ (f : K → ℝ))
      (fun {f C} hC hle ↦ lp.norm_le_of_forall_le hC fun x ↦ by
        simpa only [Real.norm_eq_abs] using hle x)
      (fun _ _ _ ↦ rfl) hbdd hcov
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

/-- **Relative compactness in `ℓ^∞(ℕ, ℝ)`**: a bounded subset `A` has compact closure if and only
if for every `ε > 0` there is a finite cover `U : Fin N → Set ℕ` of `Set.univ` on each piece of
which every `x ∈ A` has oscillation strictly less than `ε`. -/
theorem isCompact_closure_top_nat_iff {A : Set (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set ℕ), (⋃ i, U i) = Set.univ ∧
        ∀ x ∈ A, ∀ i : Fin N, ∀ m ∈ U i, ∀ n ∈ U i, |x m - x n| < ε := by
  rw [isCompact_closure_top_iff_finite_cover_osc]
  refine ⟨fun ⟨_, hcov⟩ ε hε ↦ ?_, fun hcov ↦ ⟨fun η ↦
    (lp.lipschitzWith_one_eval ∞ η).isBounded_image hA, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨N, U, hU, hosc⟩ := hcov ε hε
    exact ⟨N, U, hU, fun x hx i m hm n hn ↦ hosc i m hm n hn x hx⟩
  · obtain ⟨N, U, hU, hosc⟩ := hcov ε hε
    exact ⟨N, U, hU, fun i ξ hξ η hη f hf ↦ hosc f hf i ξ hξ η hη⟩

end LInftyCompactness

end lp

namespace BoundedContinuousFunction

section BCCompactness

/-- **Relative compactness in `BC(K)` (`K →ᵇ ℝ`)**: for an arbitrary topological space `K`, a
subset `B : Set (K →ᵇ ℝ)` has compact closure if and only if `B` is pointwise bounded at every
`η : K` and admits for every `ε > 0` a finite open cover `U : Fin N → Set K` of `Set.univ` on each
piece of which every `f ∈ B` has oscillation strictly less than `ε`. -/
theorem isCompact_closure_iff_open_cover_osc {K : Type*} [TopologicalSpace K]
    {B : Set (K →ᵇ ℝ)} :
    IsCompact (closure B) ↔
      (∀ η : K, Bornology.IsBounded ((fun f : K →ᵇ ℝ ↦ f η) '' B)) ∧
        ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set K), (∀ i, IsOpen (U i)) ∧
          (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ ξ ∈ U i, ∀ η ∈ U i, ∀ f ∈ B, |f ξ - f η| < ε := by
  constructor
  · intro hcomp
    have htb : TotallyBounded B := hcomp.totallyBounded.subset subset_closure
    have hbdd : ∀ η : K, Bornology.IsBounded ((fun f : K →ᵇ ℝ ↦ f η) '' B) := fun η ↦ by
      have hlip : LipschitzWith 1 (fun f : K →ᵇ ℝ ↦ f η) :=
        LipschitzWith.mk_one fun f g ↦ dist_coe_le_dist η
      exact hlip.isBounded_image htb.isBounded
    refine ⟨hbdd, fun ε hε ↦ ?_⟩
    obtain ⟨N, U, hform, hcov, hosc⟩ := exists_preimage_ball_cover_osc_of_totallyBounded
      (fun f : K →ᵇ ℝ ↦ (f : K → ℝ))
      (fun f x ↦ by
        simpa only [Real.norm_eq_abs] using norm_coe_le_norm f x)
      (fun _ _ _ ↦ rfl) htb hε
    refine ⟨N, U, fun i ↦ ?_, hcov, hosc⟩
    rcases hform i with hU | ⟨S, hS_fin, c, hU⟩
    · rw [hU]; exact isOpen_univ
    · rw [← hU]
      exact Metric.isOpen_ball.preimage (continuous_pi fun g ↦ g.val.continuous)
  · rintro ⟨hbdd, hcov⟩
    have htb : TotallyBounded B := totallyBounded_of_pointwise_bdd_and_finite_cover_osc
      (fun f : K →ᵇ ℝ ↦ (f : K → ℝ))
      (fun {f C} hC hle ↦ (norm_le hC).mpr fun x ↦ by
        simpa only [Real.norm_eq_abs] using hle x)
      (fun _ _ _ ↦ rfl) hbdd fun ε hε ↦ by
        obtain ⟨N, U, -, hU, hosc⟩ := hcov ε hε
        exact ⟨N, U, hU, hosc⟩
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

end BCCompactness

end BoundedContinuousFunction

/-! ### Non-vacuity and sharpness witnesses -/

namespace ZeroAtInftyContinuousMap

section Witnesses

/-- The canonical counterexample set `A = {e_0 + e_{n+1} | n : ℕ}` in `C₀(ℕ, ℝ)`, which is
bounded and equinormed with respect to `prefixSeminorm`, while `A - A` is not equinormed and
`closure A` is not compact. -/
noncomputable def equinormedNotCompactSet : Set C₀(ℕ, ℝ) :=
  {x : C₀(ℕ, ℝ) | ∃ n : ℕ, x = single 0 (1 : ℝ) + single (n + 1) (1 : ℝ)}

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.equinormedNotCompactSet`. -/
theorem equinormedNotCompactSet_def :
    equinormedNotCompactSet =
      {x : C₀(ℕ, ℝ) | ∃ n : ℕ, x = single 0 (1 : ℝ) + single (n + 1) (1 : ℝ)} :=
  rfl

/-- Membership characterization for `ZeroAtInftyContinuousMap.equinormedNotCompactSet`. -/
@[simp, grind =]
theorem mem_equinormedNotCompactSet_iff {x : C₀(ℕ, ℝ)} :
    x ∈ equinormedNotCompactSet ↔ ∃ n : ℕ, x = single 0 (1 : ℝ) + single (n + 1) (1 : ℝ) :=
  Iff.rfl

/-- `equinormedNotCompactSet` is bounded in `C₀(ℕ, ℝ)`. -/
theorem isBounded_equinormedNotCompactSet : Bornology.IsBounded equinormedNotCompactSet := by
  refine Metric.isBounded_closedBall (x := (0 : C₀(ℕ, ℝ))) (r := 1) |>.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le zero_le_one).mpr fun k ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, single_apply, Real.norm_eq_abs]
  split_ifs with h0 h1
  · omega
  · norm_num
  · norm_num
  · norm_num

/-- `equinormedNotCompactSet` is equinormed with respect to `prefixSeminorm`. -/
theorem isEquinormed_equinormedNotCompactSet :
    Seminorm.IsEquinormed prefixSeminorm equinormedNotCompactSet := by
  intro ε hε
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  let z : C₀(ℕ, ℝ) := single 0 (1 : ℝ) + single (n + 1) (1 : ℝ)
  change ‖z‖ ≤ ε + prefixSeminorm 0 z
  have hnorm : ‖z‖ ≤ 1 := by
    refine (norm_le zero_le_one).mpr fun k ↦ ?_
    simp only [z, FunLike.coe_add, Pi.add_apply, single_apply, Real.norm_eq_abs]
    split_ifs with h0 h1
    · omega
    · norm_num
    · norm_num
    · norm_num
  have hpre : 1 ≤ prefixSeminorm 0 z := by
    have h0 : |z 0| = 1 := by
      simp [z, single_apply]
    exact h0 ▸ coe_le_prefixSeminorm z (le_refl 0)
  linarith

/-- Sharpness witness: `equinormedNotCompactSet - equinormedNotCompactSet` is NOT equinormed
with respect to `prefixSeminorm`. -/
theorem not_isEquinormed_sub_equinormedNotCompactSet :
    ¬ Seminorm.IsEquinormed prefixSeminorm (equinormedNotCompactSet - equinormedNotCompactSet) := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  let x : C₀(ℕ, ℝ) := single 0 (1 : ℝ) + single (N + 1) (1 : ℝ)
  let y : C₀(ℕ, ℝ) := single 0 (1 : ℝ) + single (N + 2) (1 : ℝ)
  have hmem : x - y ∈ equinormedNotCompactSet - equinormedNotCompactSet :=
    Set.sub_mem_sub ⟨N, rfl⟩ ⟨N + 1, rfl⟩
  have hle : ‖x - y‖ ≤ 1 / 2 + prefixSeminorm N (x - y) := hN (x - y) hmem
  have hpre : prefixSeminorm N (x - y) = 0 := by
    refine le_antisymm ((prefixSeminorm_le_iff le_rfl).mpr fun k hk ↦ ?_) (apply_nonneg _ _)
    have hk1 : k ≠ N + 1 := by omega
    have hk2 : k ≠ N + 2 := by omega
    simp [x, y, single_apply, hk1, hk2]
  have h1 : 1 ≤ ‖x - y‖ := by
    have hval : |(x - y) (N + 1)| = 1 := by
      simp only [x, y, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, single_apply]
      have hne : N + 1 ≠ N + 2 := by omega
      have hne0 : N + 1 ≠ 0 := by omega
      rw [ite_eq_right hne0, ite_true, ite_eq_right hne, zero_add, zero_add, sub_zero, abs_one]
    simpa only [hval, Real.norm_eq_abs] using norm_coe_le_norm (x - y) (N + 1)
  linarith

/-- Sharpness witness: `closure equinormedNotCompactSet` is NOT compact in `C₀(ℕ, ℝ)`. -/
theorem not_isCompact_closure_equinormedNotCompactSet :
    ¬ IsCompact (closure equinormedNotCompactSet) := by
  intro hcomp
  rw [Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub
    isNormingDirected_prefixSeminorm hasBoundedCauchySubseq_prefixSeminorm] at hcomp
  exact not_isEquinormed_sub_equinormedNotCompactSet hcomp.2

/-- Infinite geometrically decaying set `{(1/2)^n • e_n | n : ℕ}` in `C₀(ℕ, ℝ)` serving as a
nontrivial positive relative-compactness witness. -/
noncomputable def geomDecaySet : Set C₀(ℕ, ℝ) :=
  {x : C₀(ℕ, ℝ) | ∃ n : ℕ, x = ((2 : ℝ)⁻¹ ^ n) • single n (1 : ℝ)}

/-- `geomDecaySet` is bounded in `C₀(ℕ, ℝ)`. -/
theorem isBounded_geomDecaySet : Bornology.IsBounded geomDecaySet := by
  refine Metric.isBounded_closedBall (x := (0 : C₀(ℕ, ℝ))) (r := 1) |>.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (by norm_num)

/-- Positive witness: `closure geomDecaySet` is compact in `C₀(ℕ, ℝ)`. -/
theorem isCompact_closure_geomDecaySet : IsCompact (closure geomDecaySet) := by
  rw [isCompact_closure_nat_iff_uniform_tail isBounded_geomDecaySet]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨N, ?_⟩
  rintro _ ⟨m, rfl⟩ n hn
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, single_apply]
  split_ifs with hnm
  · subst hnm
    rw [mul_one, abs_of_nonneg (by positivity)]
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact hpow.trans_lt hN
  · simpa only [mul_zero, abs_zero] using hε

end Witnesses

end ZeroAtInftyContinuousMap

namespace lp

section Witnesses

/-- Infinite geometrically decaying set `{(1/2)^n • e_n | n : ℕ}` in `ℓ¹(ℕ, ℝ)` serving as a
nontrivial positive relative-compactness witness. -/
noncomputable def geomDecaySet : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  {x : lp (fun _ : ℕ ↦ ℝ) 1 | ∃ n : ℕ, x = ((2 : ℝ)⁻¹ ^ n) • lp.single 1 n (1 : ℝ)}

/-- Infinite bounded unit-basis set `{e_n | n : ℕ}` in `ℓ¹(ℕ, ℝ)` serving as a bounded
non-precompact sharpness witness. -/
noncomputable def unitSingleSet : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  {x : lp (fun _ : ℕ ↦ ℝ) 1 | ∃ n : ℕ, x = lp.single 1 n (1 : ℝ)}

/-- `lp.geomDecaySet` is bounded in `ℓ¹(ℕ, ℝ)`. -/
theorem isBounded_geomDecaySet : Bornology.IsBounded geomDecaySet := by
  refine Metric.isBounded_closedBall (x := (0 : lp (fun _ : ℕ ↦ ℝ) 1)) (r := 1) |>.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, lp.norm_single (by norm_num), norm_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (by norm_num)

/-- Positive witness: `closure lp.geomDecaySet` is compact in `ℓ¹(ℕ, ℝ)`. -/
theorem isCompact_closure_geomDecaySet : IsCompact (closure geomDecaySet) := by
  rw [isCompact_closure_one_iff_uniform_tail isBounded_geomDecaySet]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨N, ?_⟩
  rintro _ ⟨m, rfl⟩
  by_cases hm : N + 1 ≤ m
  · have hsingle : (fun k : ℕ ↦ |(((2 : ℝ)⁻¹ ^ m • lp.single 1 m (1 : ℝ) :
        lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) (N + 1 + k)|) =
        Pi.single (m - (N + 1)) ((2 : ℝ)⁻¹ ^ m) := by
      ext k
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
      by_cases hkm : k = m - (N + 1)
      · have hmk : N + 1 + k = m := by omega
        rw [ite_eq_left hmk, ite_eq_left hkm, mul_one, abs_of_nonneg (by positivity)]
      · have hmk : N + 1 + k ≠ m := by omega
        rw [ite_eq_right hmk, ite_eq_right hkm, mul_zero, abs_zero]
    rw [hsingle, tsum_pi_single]
    have hpow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact hpow.trans_lt hN
  · have hall : ∀ k : ℕ, |(((2 : ℝ)⁻¹ ^ m • lp.single 1 m (1 : ℝ) :
        lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) (N + 1 + k)| = 0 := fun k ↦ by
      have hk : N + 1 + k ≠ m := by omega
      simp [lp.single_apply, hk]
    simpa only [hall, tsum_zero] using hε

/-- `lp.unitSingleSet` is bounded in `ℓ¹(ℕ, ℝ)`. -/
theorem isBounded_unitSingleSet : Bornology.IsBounded unitSingleSet := by
  refine Metric.isBounded_closedBall (x := (0 : lp (fun _ : ℕ ↦ ℝ) 1)) (r := 1) |>.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num), norm_one]

/-- Sharpness witness: `closure lp.unitSingleSet` is NOT compact in `ℓ¹(ℕ, ℝ)`. -/
theorem not_isCompact_closure_unitSingleSet : ¬ IsCompact (closure unitSingleSet) := by
  intro hcomp
  rw [isCompact_closure_one_iff_uniform_tail isBounded_unitSingleSet] at hcomp
  obtain ⟨N, hN⟩ := hcomp (1 / 2) (by norm_num)
  have hlt := hN (lp.single 1 (N + 1) (1 : ℝ)) ⟨N + 1, rfl⟩
  have hsingle : (fun k : ℕ ↦ |((lp.single 1 (N + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1) :
      ℕ → ℝ) (N + 1 + k)|) = Pi.single 0 (1 : ℝ) := by
    ext k
    simp only [lp.single_apply, Pi.single_apply]
    by_cases hk : k = 0
    · rw [hk, add_zero, ite_eq_left rfl, ite_eq_left rfl, abs_one]
    · have hne : N + 1 + k ≠ N + 1 := by omega
      rw [ite_eq_right hne, ite_eq_right hk, abs_zero]
  rw [hsingle, tsum_pi_single] at hlt
  norm_num at hlt

end Witnesses

end lp
