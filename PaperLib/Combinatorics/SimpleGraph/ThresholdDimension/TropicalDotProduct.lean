module

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.Dimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Tropical and Classical Dot Product Representations of Simple Graphs

This module defines min-plus tropical, max-plus tropical, and classical Euclidean dot product
representations and their associated dimension invariants on canonical `SimpleGraph`,
`MinTropical (WithTop ℝ)`, and `MaxTropical (WithBot ℝ)` carriers (`def:td_trop_dpr`):

1. **Tropical inner-product characterizations**:
   - `SimpleGraph.trop_le_dotProduct_minTropical_iff` and
     `SimpleGraph.trop_le_dotProduct_maxTropical_iff`.
2. **Representation predicates, positive rescaling, real reduction, and classical existence
   (`thm:td_trop_api`)**:
   - `SimpleGraph.IsMinTropicalDotProductRep`, `SimpleGraph.HasMinTropicalDotProductRep`,
     `SimpleGraph.IsMaxTropicalDotProductRep`, `SimpleGraph.HasMaxTropicalDotProductRep`,
     `SimpleGraph.IsDotProductRep`, and `SimpleGraph.HasDotProductRep`, with monotonicity,
     embedding/isomorphism functoriality, `.rescale`, `0`-dimensional boundary iff lemmas,
     finite-real coordinate reductions (`exists_real_isMinTropicalDotProductRep`,
     `exists_real_isMaxTropicalDotProductRep`), and classical edge-incidence existence
     (`hasDotProductRep_card_edgeSet`, `exists_hasDotProductRep_of_finite`).
3. **Dimension invariants**:
   - `SimpleGraph.minTropicalDotProductDim`, `SimpleGraph.maxTropicalDotProductDim`, and
     `SimpleGraph.dotProductDim`, with `sInf` characterizations, functoriality, and
     `0`-dimension characterizations.

## Main declarations

- `SimpleGraph.trop_le_dotProduct_minTropical_iff`, `SimpleGraph.trop_le_dotProduct_maxTropical_iff`
- `SimpleGraph.IsMinTropicalDotProductRep`, `SimpleGraph.HasMinTropicalDotProductRep`,
  `SimpleGraph.IsMaxTropicalDotProductRep`, `SimpleGraph.HasMaxTropicalDotProductRep`,
  `SimpleGraph.IsDotProductRep`, `SimpleGraph.HasDotProductRep`
- `SimpleGraph.IsMinTropicalDotProductRep.rescale`,
  `SimpleGraph.IsMaxTropicalDotProductRep.rescale`, `SimpleGraph.IsDotProductRep.rescale`
- `SimpleGraph.exists_real_isMinTropicalDotProductRep`,
  `SimpleGraph.exists_real_isMaxTropicalDotProductRep`,
  `SimpleGraph.hasDotProductRep_card_edgeSet`, `SimpleGraph.exists_hasDotProductRep_of_finite`
- `SimpleGraph.minTropicalDotProductDim`, `SimpleGraph.maxTropicalDotProductDim`,
  `SimpleGraph.dotProductDim`

## References

* Sean Bailey, David Brown, Michael Snyder, Nicole Turner, *Dot Product Representations of
  Graphs Using Tropical Arithmetic*, arXiv:2402.14953 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Tropical inner product evaluations and helpers -/

section TropicalInner

private lemma trop_le_sum_maxTropical_iff {ι : Type*} (s : Finset ι)
    (g : ι → MaxTropical (WithBot ℝ)) (t : ℝ) :
    MaxTropical.trop (t : WithBot ℝ) ≤ ∑ i ∈ s, g i ↔
      ∃ i ∈ s, MaxTropical.trop (t : WithBot ℝ) ≤ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← MaxTropical.untrop_le_iff]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← MaxTropical.untrop_le_iff, MaxTropical.untrop_add, le_max_iff]
    simp only [MaxTropical.untrop_le_iff, ih, Finset.mem_insert, exists_eq_or_imp]

/-- A threshold `t` is at most the min-plus tropical dot product `u ⬝ᵥ v` iff every coordinate sum
`untrop (u i) + untrop (v i)` is at least `t`. -/
theorem trop_le_dotProduct_minTropical_iff {k : ℕ} {t : ℝ}
    {u v : Fin k → MinTropical (WithTop ℝ)} :
    MinTropical.trop (t : WithTop ℝ) ≤ u ⬝ᵥ v ↔
      ∀ i : Fin k, (t : WithTop ℝ) ≤ MinTropical.untrop (u i) + MinTropical.untrop (v i) := by
  rw [dotProduct, ← IdempotentSemiring.tsum_def, IdempotentSemiring.le_tsum_iff]
  simp only [Finset.mem_univ, forall_true_left, ← MinTropical.untrop_le_iff,
    MinTropical.untrop_trop, MinTropical.untrop_mul]

/-- A threshold `t` is at most the max-plus tropical dot product `u ⬝ᵥ v` iff some coordinate sum
`untrop (u i) + untrop (v i)` is at least `t`. -/
theorem trop_le_dotProduct_maxTropical_iff {k : ℕ} {t : ℝ}
    {u v : Fin k → MaxTropical (WithBot ℝ)} :
    MaxTropical.trop (t : WithBot ℝ) ≤ u ⬝ᵥ v ↔
      ∃ i : Fin k, (t : WithBot ℝ) ≤ MaxTropical.untrop (u i) + MaxTropical.untrop (v i) := by
  rw [dotProduct, trop_le_sum_maxTropical_iff]
  simp only [Finset.mem_univ, true_and, ← MaxTropical.untrop_le_iff, MaxTropical.untrop_trop,
    MaxTropical.untrop_mul]

private def padZeroVec {α : Type*} [Zero α] {k m : ℕ} (x : Fin k → α) : Fin m → α :=
  fun i ↦ if hi : i.val < k then x ⟨i.val, hi⟩ else 0

private lemma dotProduct_padZero {α : Type*} [NonUnitalNonAssocSemiring α] {k m : ℕ}
    (hkm : k ≤ m) (x y : Fin k → α) :
    (padZeroVec x : Fin m → α) ⬝ᵥ padZeroVec y = x ⬝ᵥ y := by
  rw [dotProduct, dotProduct]
  let s : Finset (Fin m) := Finset.univ.map (Fin.castLEEmb hkm)
  rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by
    have hjlt : ¬ j.val < k := fun h ↦
      hj (Finset.mem_map.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padZeroVec, hjlt], Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [padZeroVec, i.isLt]

private lemma rescale_real_le_iff {t₁ t₂ x y : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    t₂ ≤ (t₂ / t₁) * x + (t₂ / t₁) * y ↔ t₁ ≤ x + y := by
  rw [← mul_add, ← div_le_iff₀' (div_pos ht₂ ht₁), div_div_eq_mul_div,
    mul_div_cancel_left₀ _ ht₂.ne']

private lemma rescale_withTop_le_iff {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (a b : WithTop ℝ) :
    (t₂ : WithTop ℝ) ≤ WithTop.map ((t₂ / t₁) * ·) a + WithTop.map ((t₂ / t₁) * ·) b ↔
      (t₁ : WithTop ℝ) ≤ a + b := by
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> try (simp; done)
  simp only [WithTop.map_coe, ← WithTop.coe_add, WithTop.coe_le_coe]
  exact rescale_real_le_iff ht₁ ht₂

private lemma rescale_withBot_le_iff {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (a b : WithBot ℝ) :
    (t₂ : WithBot ℝ) ≤ WithBot.map ((t₂ / t₁) * ·) a + WithBot.map ((t₂ / t₁) * ·) b ↔
      (t₁ : WithBot ℝ) ≤ a + b := by
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;> try (simp; done)
  simp only [WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact rescale_real_le_iff ht₁ ht₂

end TropicalInner

/-! ### Min-plus tropical dot product representations -/

section MinTropicalDPR

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `f : V → Fin k → MinTropical (WithTop ℝ)` is a min-plus tropical dot product representation of
`G` at threshold `t > 0` if distinct vertices `u ≠ v` satisfy `G.Adj u v ↔ trop t ≤ f u ⬝ᵥ f v`. -/
@[expose]
def IsMinTropicalDotProductRep (G : SimpleGraph V) {k : ℕ}
    (f : V → Fin k → MinTropical (WithTop ℝ)) (t : ℝ) : Prop :=
  0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ MinTropical.trop (t : WithTop ℝ) ≤ f u ⬝ᵥ f v)

lemma isMinTropicalDotProductRep_def (G : SimpleGraph V) {k : ℕ}
    (f : V → Fin k → MinTropical (WithTop ℝ)) (t : ℝ) :
    G.IsMinTropicalDotProductRep f t =
      (0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ MinTropical.trop (t : WithTop ℝ) ≤ f u ⬝ᵥ f v)) := rfl

@[simp, grind =]
theorem isMinTropicalDotProductRep_iff {k : ℕ}
    {f : V → Fin k → MinTropical (WithTop ℝ)} {t : ℝ} :
    G.IsMinTropicalDotProductRep f t ↔
      0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ MinTropical.trop (t : WithTop ℝ) ≤ f u ⬝ᵥ f v) := Iff.rfl

theorem isMinTropicalDotProductRep_of_real_iff {k : ℕ} {f : V → Fin k → ℝ} {t : ℝ} :
    G.IsMinTropicalDotProductRep (fun v i ↦ MinTropical.trop (f v i : WithTop ℝ)) t ↔
      0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∀ i : Fin k, t ≤ f u i + f v i) := by
  simp only [isMinTropicalDotProductRep_iff, trop_le_dotProduct_minTropical_iff,
    MinTropical.untrop_trop, ← WithTop.coe_add, WithTop.coe_le_coe]

/-- Construct a min-plus tropical DPR from real-valued coordinates. -/
theorem isMinTropicalDotProductRep_of_real {k : ℕ} {f : V → Fin k → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∀ i : Fin k, t ≤ f u i + f v i)) :
    G.IsMinTropicalDotProductRep (fun v i ↦ MinTropical.trop (f v i : WithTop ℝ)) t :=
  isMinTropicalDotProductRep_of_real_iff.mpr ⟨ht, hf⟩

theorem isMinTropicalDotProductRep_zero_iff {f : V → Fin 0 → MinTropical (WithTop ℝ)} {t : ℝ} :
    G.IsMinTropicalDotProductRep f t ↔ 0 < t ∧ G = ⊤ := by
  rw [isMinTropicalDotProductRep_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [trop_le_dotProduct_minTropical_iff, IsEmpty.forall_iff, iff_true, SimpleGraph.ext_iff,
    funext_iff, top_adj, eq_iff_iff]
  exact ⟨fun h u v ↦ ⟨fun hadj ↦ hadj.ne, fun hne ↦ h hne⟩, fun h u v huv ↦ (h u v).mpr huv⟩

theorem Embedding.isMinTropicalDotProductRep (e : G ↪g H) {k : ℕ}
    {f : W → Fin k → MinTropical (WithTop ℝ)} {t : ℝ} (hf : H.IsMinTropicalDotProductRep f t) :
    G.IsMinTropicalDotProductRep (f ∘ e) t :=
  ⟨hf.1, fun _ _ huv ↦ e.map_adj_iff.symm.trans (hf.2 (e.injective.ne huv))⟩

theorem IsMinTropicalDotProductRep.induce {k : ℕ} {f : V → Fin k → MinTropical (WithTop ℝ)}
    {t : ℝ} (hf : G.IsMinTropicalDotProductRep f t) (S : Set V) :
    (G.induce S).IsMinTropicalDotProductRep (f ∘ Subtype.val) t :=
  (Embedding.induce S).isMinTropicalDotProductRep hf

theorem Iso.isMinTropicalDotProductRep_iff (e : G ≃g H) {k : ℕ}
    {f : W → Fin k → MinTropical (WithTop ℝ)} {t : ℝ} :
    G.IsMinTropicalDotProductRep (f ∘ e) t ↔ H.IsMinTropicalDotProductRep f t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using e.symm.toEmbedding.isMinTropicalDotProductRep h,
    e.toEmbedding.isMinTropicalDotProductRep⟩

/-- Positive threshold rescaling of a min-plus tropical DPR. -/
theorem IsMinTropicalDotProductRep.rescale {k : ℕ}
    {f : V → Fin k → MinTropical (WithTop ℝ)} {t₁ t₂ : ℝ}
    (hf : G.IsMinTropicalDotProductRep f t₁) (ht₂ : 0 < t₂) :
    G.IsMinTropicalDotProductRep
      (fun v i ↦ MinTropical.trop (WithTop.map ((t₂ / t₁) * ·) (MinTropical.untrop (f v i))))
      t₂ := by
  refine ⟨ht₂, fun u v huv ↦ ?_⟩
  rw [hf.2 huv, trop_le_dotProduct_minTropical_iff, trop_le_dotProduct_minTropical_iff]
  exact forall_congr' fun i ↦ (rescale_withTop_le_iff hf.1 ht₂ _ _).symm

/-- On a finite vertex type, any min-plus tropical DPR reduces to finite real coordinates. -/
theorem exists_real_isMinTropicalDotProductRep [Finite V] {G : SimpleGraph V} {k : ℕ}
    {f : V → Fin k → MinTropical (WithTop ℝ)} {t : ℝ} (hf : G.IsMinTropicalDotProductRep f t) :
    ∃ w : V → Fin k → ℝ,
      G.IsMinTropicalDotProductRep (fun v i ↦ MinTropical.trop (w v i : WithTop ℝ)) t := by
  let _ := Fintype.ofFinite V
  classical
  let val : V × Fin k → ℝ := fun p ↦
    WithTop.recTopCoe (t / 2) (fun r ↦ t - r) (MinTropical.untrop (f p.1 p.2))
  let S : Finset ℝ := insert (t / 2) (Finset.univ.image val)
  let M : ℝ := S.max' ⟨t / 2, Finset.mem_insert_self _ _⟩
  have ht2 : t / 2 ≤ M := Finset.le_max' S _ (Finset.mem_insert_self _ _)
  have hval : ∀ u i (r : ℝ), MinTropical.untrop (f u i) = (r : WithTop ℝ) → t - r ≤ M := by
    intro u i r hr
    simpa [val, hr] using Finset.le_max' S _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem val (Finset.mem_univ (u, i))))
  refine ⟨fun v i ↦ WithTop.recTopCoe M id (MinTropical.untrop (f v i)),
    isMinTropicalDotProductRep_of_real hf.1 fun u v huv ↦ ?_⟩
  rw [hf.2 huv, trop_le_dotProduct_minTropical_iff]
  refine forall_congr' fun i ↦ ?_
  cases hu : MinTropical.untrop (f u i) using WithTop.recTopCoe <;>
    cases hv : MinTropical.untrop (f v i) using WithTop.recTopCoe
  · simpa [hu, hv] using show t ≤ M + M by linarith
  · rename_i s; have := hval v i s hv; simpa [hu, hv] using show t ≤ M + s by linarith
  · rename_i r; have := hval u i r hu; simpa [hu, hv] using show t ≤ r + M by linarith
  · simp [← WithTop.coe_add]

/-- `G` admits a `k`-dimensional min-plus tropical dot product representation. -/
@[expose]
def HasMinTropicalDotProductRep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (f : V → Fin k → MinTropical (WithTop ℝ)) (t : ℝ), G.IsMinTropicalDotProductRep f t

lemma hasMinTropicalDotProductRep_def (G : SimpleGraph V) (k : ℕ) :
    G.HasMinTropicalDotProductRep k =
      ∃ (f : V → Fin k → MinTropical (WithTop ℝ)) (t : ℝ), G.IsMinTropicalDotProductRep f t := rfl

@[simp, grind =]
theorem hasMinTropicalDotProductRep_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasMinTropicalDotProductRep k ↔
      ∃ (f : V → Fin k → MinTropical (WithTop ℝ)) (t : ℝ), G.IsMinTropicalDotProductRep f t :=
  Iff.rfl

theorem hasMinTropicalDotProductRep_zero_iff {G : SimpleGraph V} :
    G.HasMinTropicalDotProductRep 0 ↔ G = ⊤ :=
  ⟨fun ⟨_, _, hf⟩ ↦ (isMinTropicalDotProductRep_zero_iff.mp hf).2,
    fun h ↦ ⟨fun _ ↦ Fin.elim0, 1, isMinTropicalDotProductRep_zero_iff.mpr ⟨zero_lt_one, h⟩⟩⟩

theorem hasMinTropicalDotProductRep_top (k : ℕ) :
    (⊤ : SimpleGraph V).HasMinTropicalDotProductRep k :=
  ⟨fun _ _ ↦ 0, 1, zero_lt_one, fun _ _ huv ↦ by simp [huv]⟩

theorem HasMinTropicalDotProductRep.mono {G : SimpleGraph V} {k m : ℕ}
    (h : G.HasMinTropicalDotProductRep k) (hkm : k ≤ m) : G.HasMinTropicalDotProductRep m :=
  let ⟨f, t, hf⟩ := h
  ⟨fun v ↦ padZeroVec (f v), t, hf.1, fun _ _ huv ↦ by rw [hf.2 huv, dotProduct_padZero hkm]⟩

theorem Embedding.hasMinTropicalDotProductRep (e : G ↪g H) {k : ℕ}
    (hH : H.HasMinTropicalDotProductRep k) : G.HasMinTropicalDotProductRep k :=
  let ⟨f, t, hf⟩ := hH; ⟨f ∘ e, t, e.isMinTropicalDotProductRep hf⟩

theorem HasMinTropicalDotProductRep.induce {k : ℕ} (hG : G.HasMinTropicalDotProductRep k)
    (S : Set V) : (G.induce S).HasMinTropicalDotProductRep k :=
  (Embedding.induce S).hasMinTropicalDotProductRep hG

theorem Iso.hasMinTropicalDotProductRep_iff (e : G ≃g H) {k : ℕ} :
    G.HasMinTropicalDotProductRep k ↔ H.HasMinTropicalDotProductRep k :=
  ⟨fun h ↦ e.symm.toEmbedding.hasMinTropicalDotProductRep h,
    fun h ↦ e.toEmbedding.hasMinTropicalDotProductRep h⟩

theorem HasMinTropicalDotProductRep.exists_one {k : ℕ} (h : G.HasMinTropicalDotProductRep k) :
    ∃ f : V → Fin k → MinTropical (WithTop ℝ), G.IsMinTropicalDotProductRep f 1 :=
  let ⟨_, _, hf⟩ := h; ⟨_, hf.rescale zero_lt_one⟩

private lemma exists_hasMinTropicalDotProductRep_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.HasMinTropicalDotProductRep k := by
  obtain ⟨T, hT, hinf⟩ :=
    hasThresholdIntersectionLe_iff.mp G.hasThresholdIntersectionLe_natCard_sub_cliqueNum
  choose w hw using fun i : Fin (Nat.card V - G.cliqueNum) ↦
    isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mp (hT i)
  refine ⟨Nat.card V - G.cliqueNum, fun v i ↦ MinTropical.trop (w i v : WithTop ℝ), 1,
    isMinTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_⟩
  have hadj : G.Adj u v ↔ (⨅ i, T i).Adj u v := by rw [hinf]
  rw [hadj, iInf_adj, and_iff_left huv]
  refine forall_congr' fun i ↦ ?_
  rw [hw i, weightedThresholdGraphLe_adj, and_iff_right huv]

end MinTropicalDPR

/-! ### Max-plus tropical dot product representations -/

section MaxTropicalDPR

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `f : V → Fin k → MaxTropical (WithBot ℝ)` is a max-plus tropical dot product representation of
`G` at threshold `t > 0` if distinct vertices `u ≠ v` satisfy `G.Adj u v ↔ trop t ≤ f u ⬝ᵥ f v`. -/
@[expose]
def IsMaxTropicalDotProductRep (G : SimpleGraph V) {k : ℕ}
    (f : V → Fin k → MaxTropical (WithBot ℝ)) (t : ℝ) : Prop :=
  0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ MaxTropical.trop (t : WithBot ℝ) ≤ f u ⬝ᵥ f v)

lemma isMaxTropicalDotProductRep_def (G : SimpleGraph V) {k : ℕ}
    (f : V → Fin k → MaxTropical (WithBot ℝ)) (t : ℝ) :
    G.IsMaxTropicalDotProductRep f t =
      (0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ MaxTropical.trop (t : WithBot ℝ) ≤ f u ⬝ᵥ f v)) := rfl

@[simp, grind =]
theorem isMaxTropicalDotProductRep_iff {k : ℕ}
    {f : V → Fin k → MaxTropical (WithBot ℝ)} {t : ℝ} :
    G.IsMaxTropicalDotProductRep f t ↔
      0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ MaxTropical.trop (t : WithBot ℝ) ≤ f u ⬝ᵥ f v) := Iff.rfl

theorem isMaxTropicalDotProductRep_of_real_iff {k : ℕ} {f : V → Fin k → ℝ} {t : ℝ} :
    G.IsMaxTropicalDotProductRep (fun v i ↦ MaxTropical.trop (f v i : WithBot ℝ)) t ↔
      0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∃ i : Fin k, t ≤ f u i + f v i) := by
  simp only [isMaxTropicalDotProductRep_iff, trop_le_dotProduct_maxTropical_iff,
    MaxTropical.untrop_trop, ← WithBot.coe_add, WithBot.coe_le_coe]

/-- Construct a max-plus tropical DPR from real-valued coordinates. -/
theorem isMaxTropicalDotProductRep_of_real {k : ℕ} {f : V → Fin k → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ∃ i : Fin k, t ≤ f u i + f v i)) :
    G.IsMaxTropicalDotProductRep (fun v i ↦ MaxTropical.trop (f v i : WithBot ℝ)) t :=
  isMaxTropicalDotProductRep_of_real_iff.mpr ⟨ht, hf⟩

theorem isMaxTropicalDotProductRep_zero_iff {f : V → Fin 0 → MaxTropical (WithBot ℝ)} {t : ℝ} :
    G.IsMaxTropicalDotProductRep f t ↔ 0 < t ∧ G = ⊥ := by
  rw [isMaxTropicalDotProductRep_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [trop_le_dotProduct_maxTropical_iff, IsEmpty.exists_iff, iff_false, SimpleGraph.ext_iff,
    funext_iff, bot_adj, eq_iff_iff]
  exact ⟨fun h u v hadj ↦ h (G.ne_of_adj hadj) hadj, fun h u v _ hadj ↦ h u v hadj⟩

theorem Embedding.isMaxTropicalDotProductRep (e : G ↪g H) {k : ℕ}
    {f : W → Fin k → MaxTropical (WithBot ℝ)} {t : ℝ} (hf : H.IsMaxTropicalDotProductRep f t) :
    G.IsMaxTropicalDotProductRep (f ∘ e) t :=
  ⟨hf.1, fun _ _ huv ↦ e.map_adj_iff.symm.trans (hf.2 (e.injective.ne huv))⟩

theorem IsMaxTropicalDotProductRep.induce {k : ℕ} {f : V → Fin k → MaxTropical (WithBot ℝ)}
    {t : ℝ} (hf : G.IsMaxTropicalDotProductRep f t) (S : Set V) :
    (G.induce S).IsMaxTropicalDotProductRep (f ∘ Subtype.val) t :=
  (Embedding.induce S).isMaxTropicalDotProductRep hf

theorem Iso.isMaxTropicalDotProductRep_iff (e : G ≃g H) {k : ℕ}
    {f : W → Fin k → MaxTropical (WithBot ℝ)} {t : ℝ} :
    G.IsMaxTropicalDotProductRep (f ∘ e) t ↔ H.IsMaxTropicalDotProductRep f t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using e.symm.toEmbedding.isMaxTropicalDotProductRep h,
    e.toEmbedding.isMaxTropicalDotProductRep⟩

/-- Positive threshold rescaling of a max-plus tropical DPR. -/
theorem IsMaxTropicalDotProductRep.rescale {k : ℕ}
    {f : V → Fin k → MaxTropical (WithBot ℝ)} {t₁ t₂ : ℝ}
    (hf : G.IsMaxTropicalDotProductRep f t₁) (ht₂ : 0 < t₂) :
    G.IsMaxTropicalDotProductRep
      (fun v i ↦ MaxTropical.trop (WithBot.map ((t₂ / t₁) * ·) (MaxTropical.untrop (f v i))))
      t₂ := by
  refine ⟨ht₂, fun u v huv ↦ ?_⟩
  rw [hf.2 huv, trop_le_dotProduct_maxTropical_iff, trop_le_dotProduct_maxTropical_iff]
  exact exists_congr fun i ↦ (rescale_withBot_le_iff hf.1 ht₂ _ _).symm

/-- On a finite vertex type, any max-plus tropical DPR reduces to finite real coordinates. -/
theorem exists_real_isMaxTropicalDotProductRep [Finite V] {G : SimpleGraph V} {k : ℕ}
    {f : V → Fin k → MaxTropical (WithBot ℝ)} {t : ℝ} (hf : G.IsMaxTropicalDotProductRep f t) :
    ∃ w : V → Fin k → ℝ,
      G.IsMaxTropicalDotProductRep (fun v i ↦ MaxTropical.trop (w v i : WithBot ℝ)) t := by
  let _ := Fintype.ofFinite V
  classical
  let val : V × Fin k → ℝ := fun p ↦
    WithBot.recBotCoe (t / 2 - 1) (fun r ↦ t - 1 - r) (MaxTropical.untrop (f p.1 p.2))
  let S : Finset ℝ := insert (t / 2 - 1) (Finset.univ.image val)
  let m : ℝ := S.min' ⟨t / 2 - 1, Finset.mem_insert_self _ _⟩
  have hm : m ≤ t / 2 - 1 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
  have hval : ∀ u i (r : ℝ), MaxTropical.untrop (f u i) = (r : WithBot ℝ) → m ≤ t - 1 - r := by
    intro u i r hr
    simpa [val, hr] using Finset.min'_le S _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem val (Finset.mem_univ (u, i))))
  refine ⟨fun v i ↦ WithBot.recBotCoe m id (MaxTropical.untrop (f v i)),
    isMaxTropicalDotProductRep_of_real hf.1 fun u v huv ↦ ?_⟩
  rw [hf.2 huv, trop_le_dotProduct_maxTropical_iff]
  refine exists_congr fun i ↦ ?_
  cases hu : MaxTropical.untrop (f u i) using WithBot.recBotCoe <;>
    cases hv : MaxTropical.untrop (f v i) using WithBot.recBotCoe
  · simpa [hu, hv] using show ¬ t ≤ m + m by linarith
  · rename_i s
    have := hval v i s hv
    simpa [hu, hv] using show ¬ t ≤ m + s by linarith
  · rename_i r
    have := hval u i r hu
    simpa [hu, hv] using show ¬ t ≤ r + m by linarith
  · simp [← WithBot.coe_add]

/-- `G` admits a `k`-dimensional max-plus tropical dot product representation. -/
@[expose]
def HasMaxTropicalDotProductRep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (f : V → Fin k → MaxTropical (WithBot ℝ)) (t : ℝ), G.IsMaxTropicalDotProductRep f t

lemma hasMaxTropicalDotProductRep_def (G : SimpleGraph V) (k : ℕ) :
    G.HasMaxTropicalDotProductRep k =
      ∃ (f : V → Fin k → MaxTropical (WithBot ℝ)) (t : ℝ), G.IsMaxTropicalDotProductRep f t := rfl

@[simp, grind =]
theorem hasMaxTropicalDotProductRep_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasMaxTropicalDotProductRep k ↔
      ∃ (f : V → Fin k → MaxTropical (WithBot ℝ)) (t : ℝ), G.IsMaxTropicalDotProductRep f t :=
  Iff.rfl

theorem hasMaxTropicalDotProductRep_zero_iff {G : SimpleGraph V} :
    G.HasMaxTropicalDotProductRep 0 ↔ G = ⊥ :=
  ⟨fun ⟨_, _, hf⟩ ↦ (isMaxTropicalDotProductRep_zero_iff.mp hf).2,
    fun h ↦ ⟨fun _ ↦ Fin.elim0, 1, isMaxTropicalDotProductRep_zero_iff.mpr ⟨zero_lt_one, h⟩⟩⟩

theorem hasMaxTropicalDotProductRep_bot (k : ℕ) :
    (⊥ : SimpleGraph V).HasMaxTropicalDotProductRep k :=
  ⟨fun _ _ ↦ 0, 1, zero_lt_one, fun _ _ _ ↦ by
    simp only [bot_adj, false_iff, trop_le_dotProduct_maxTropical_iff, MaxTropical.untrop_zero,
      WithBot.bot_add, not_exists, not_le, WithBot.bot_lt_coe, implies_true]⟩

theorem HasMaxTropicalDotProductRep.mono {G : SimpleGraph V} {k m : ℕ}
    (h : G.HasMaxTropicalDotProductRep k) (hkm : k ≤ m) : G.HasMaxTropicalDotProductRep m :=
  let ⟨f, t, hf⟩ := h
  ⟨fun v ↦ padZeroVec (f v), t, hf.1, fun _ _ huv ↦ by rw [hf.2 huv, dotProduct_padZero hkm]⟩

theorem Embedding.hasMaxTropicalDotProductRep (e : G ↪g H) {k : ℕ}
    (hH : H.HasMaxTropicalDotProductRep k) : G.HasMaxTropicalDotProductRep k :=
  let ⟨f, t, hf⟩ := hH; ⟨f ∘ e, t, e.isMaxTropicalDotProductRep hf⟩

theorem HasMaxTropicalDotProductRep.induce {k : ℕ} (hG : G.HasMaxTropicalDotProductRep k)
    (S : Set V) : (G.induce S).HasMaxTropicalDotProductRep k :=
  (Embedding.induce S).hasMaxTropicalDotProductRep hG

theorem Iso.hasMaxTropicalDotProductRep_iff (e : G ≃g H) {k : ℕ} :
    G.HasMaxTropicalDotProductRep k ↔ H.HasMaxTropicalDotProductRep k :=
  ⟨fun h ↦ e.symm.toEmbedding.hasMaxTropicalDotProductRep h,
    fun h ↦ e.toEmbedding.hasMaxTropicalDotProductRep h⟩

theorem HasMaxTropicalDotProductRep.exists_one {k : ℕ} (h : G.HasMaxTropicalDotProductRep k) :
    ∃ f : V → Fin k → MaxTropical (WithBot ℝ), G.IsMaxTropicalDotProductRep f 1 :=
  let ⟨_, _, hf⟩ := h; ⟨_, hf.rescale zero_lt_one⟩

private lemma exists_hasMaxTropicalDotProductRep_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.HasMaxTropicalDotProductRep k := by
  obtain ⟨T, hT, hsup⟩ :=
    hasThresholdDimensionLe_iff.mp G.hasThresholdDimensionLe_natCard_sub_indepNum
  choose w hw using fun i : Fin (Nat.card V - G.indepNum) ↦
    isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mp (hT i)
  refine ⟨Nat.card V - G.indepNum, fun v i ↦ MaxTropical.trop (w i v : WithBot ℝ), 1,
    isMaxTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_⟩
  have hadj : G.Adj u v ↔ (⨆ i, T i).Adj u v := by rw [hsup]
  rw [hadj, iSup_adj]
  refine exists_congr fun i ↦ ?_
  rw [hw i, weightedThresholdGraphLe_adj, and_iff_right huv]

end MaxTropicalDPR

/-! ### Classical Euclidean dot product representations -/

section ClassicalDPR

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `f : V → Fin k → ℝ` is a classical Euclidean dot product representation of `G` at threshold
`t > 0` if distinct vertices `u ≠ v` satisfy `G.Adj u v ↔ t ≤ f u ⬝ᵥ f v`. -/
@[expose]
def IsDotProductRep (G : SimpleGraph V) {k : ℕ} (f : V → Fin k → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ t ≤ f u ⬝ᵥ f v)

lemma isDotProductRep_def (G : SimpleGraph V) {k : ℕ} (f : V → Fin k → ℝ) (t : ℝ) :
    G.IsDotProductRep f t = (0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ t ≤ f u ⬝ᵥ f v)) := rfl

@[simp, grind =]
theorem isDotProductRep_iff {k : ℕ} {f : V → Fin k → ℝ} {t : ℝ} :
    G.IsDotProductRep f t ↔ 0 < t ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ t ≤ f u ⬝ᵥ f v) :=
  Iff.rfl

theorem isDotProductRep_zero_iff {f : V → Fin 0 → ℝ} {t : ℝ} :
    G.IsDotProductRep f t ↔ 0 < t ∧ G = ⊥ := by
  rw [isDotProductRep_iff]
  refine and_congr_right fun ht ↦ ?_
  have hnot : ∀ u v : V, ¬ t ≤ f u ⬝ᵥ f v := fun _ _ ↦ by simp [dotProduct, ht]
  simp only [SimpleGraph.ext_iff, funext_iff, bot_adj, eq_iff_iff]
  exact ⟨fun h u v ↦ ⟨fun hadj ↦ hnot u v ((h (G.ne_of_adj hadj)).mp hadj), False.elim⟩,
    fun h u v _ ↦ (h u v).trans ⟨False.elim, fun hle ↦ (hnot u v hle).elim⟩⟩

theorem Embedding.isDotProductRep (e : G ↪g H) {k : ℕ} {f : W → Fin k → ℝ} {t : ℝ}
    (hf : H.IsDotProductRep f t) : G.IsDotProductRep (f ∘ e) t :=
  ⟨hf.1, fun _ _ huv ↦ e.map_adj_iff.symm.trans (hf.2 (e.injective.ne huv))⟩

theorem IsDotProductRep.induce {k : ℕ} {f : V → Fin k → ℝ} {t : ℝ}
    (hf : G.IsDotProductRep f t) (S : Set V) : (G.induce S).IsDotProductRep (f ∘ Subtype.val) t :=
  (Embedding.induce S).isDotProductRep hf

theorem Iso.isDotProductRep_iff (e : G ≃g H) {k : ℕ} {f : W → Fin k → ℝ} {t : ℝ} :
    G.IsDotProductRep (f ∘ e) t ↔ H.IsDotProductRep f t :=
  ⟨fun h ↦ by simpa [Function.comp_def] using e.symm.toEmbedding.isDotProductRep h,
    e.toEmbedding.isDotProductRep⟩

/-- Positive threshold rescaling of a classical dot product representation by `√(t₂ / t₁)`. -/
theorem IsDotProductRep.rescale {k : ℕ} {f : V → Fin k → ℝ} {t₁ t₂ : ℝ}
    (hf : G.IsDotProductRep f t₁) (ht₂ : 0 < t₂) :
    G.IsDotProductRep (fun v i ↦ Real.sqrt (t₂ / t₁) * f v i) t₂ := by
  refine ⟨ht₂, fun u v huv ↦ ?_⟩
  have hsq := Real.mul_self_sqrt (div_pos ht₂ hf.1).le
  have hdot : (fun i ↦ Real.sqrt (t₂ / t₁) * f u i) ⬝ᵥ (fun i ↦ Real.sqrt (t₂ / t₁) * f v i) =
      (t₂ / t₁) * (f u ⬝ᵥ f v) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, mul_left_comm (f u i), ← mul_assoc, hsq]
  rw [hf.2 huv, hdot, ← div_le_iff₀' (div_pos ht₂ hf.1), div_div_eq_mul_div,
    mul_div_cancel_left₀ _ ht₂.ne']

/-- `G` admits a `k`-dimensional classical Euclidean dot product representation. -/
@[expose]
def HasDotProductRep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (f : V → Fin k → ℝ) (t : ℝ), G.IsDotProductRep f t

lemma hasDotProductRep_def (G : SimpleGraph V) (k : ℕ) :
    G.HasDotProductRep k = ∃ (f : V → Fin k → ℝ) (t : ℝ), G.IsDotProductRep f t := rfl

@[simp, grind =]
theorem hasDotProductRep_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasDotProductRep k ↔ ∃ (f : V → Fin k → ℝ) (t : ℝ), G.IsDotProductRep f t := Iff.rfl

theorem hasDotProductRep_zero_iff {G : SimpleGraph V} : G.HasDotProductRep 0 ↔ G = ⊥ :=
  ⟨fun ⟨_, _, hf⟩ ↦ (isDotProductRep_zero_iff.mp hf).2,
    fun h ↦ ⟨fun _ ↦ Fin.elim0, 1, isDotProductRep_zero_iff.mpr ⟨zero_lt_one, h⟩⟩⟩

theorem hasDotProductRep_bot (k : ℕ) : (⊥ : SimpleGraph V).HasDotProductRep k :=
  ⟨fun _ _ ↦ 0, 1, zero_lt_one, fun _ _ _ ↦ by simp [dotProduct]⟩

theorem HasDotProductRep.mono {G : SimpleGraph V} {k m : ℕ}
    (h : G.HasDotProductRep k) (hkm : k ≤ m) : G.HasDotProductRep m :=
  let ⟨f, t, hf⟩ := h
  ⟨fun v ↦ padZeroVec (f v), t, hf.1, fun _ _ huv ↦ by rw [hf.2 huv, dotProduct_padZero hkm]⟩

theorem Embedding.hasDotProductRep (e : G ↪g H) {k : ℕ} (hH : H.HasDotProductRep k) :
    G.HasDotProductRep k :=
  let ⟨f, t, hf⟩ := hH; ⟨f ∘ e, t, e.isDotProductRep hf⟩

theorem HasDotProductRep.induce {k : ℕ} (hG : G.HasDotProductRep k) (S : Set V) :
    (G.induce S).HasDotProductRep k :=
  (Embedding.induce S).hasDotProductRep hG

theorem Iso.hasDotProductRep_iff (e : G ≃g H) {k : ℕ} :
    G.HasDotProductRep k ↔ H.HasDotProductRep k :=
  ⟨fun h ↦ e.symm.toEmbedding.hasDotProductRep h, fun h ↦ e.toEmbedding.hasDotProductRep h⟩

theorem HasDotProductRep.exists_one {k : ℕ} (h : G.HasDotProductRep k) :
    ∃ f : V → Fin k → ℝ, G.IsDotProductRep f 1 :=
  let ⟨_, _, hf⟩ := h; ⟨_, hf.rescale zero_lt_one⟩

/-- Every finite simple graph `G` admits a classical DPR of dimension `Nat.card G.edgeSet`. -/
theorem hasDotProductRep_card_edgeSet [Finite V] (G : SimpleGraph V) :
    G.HasDotProductRep (Nat.card G.edgeSet) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.edgeSet
  classical
  let e : G.edgeSet ≃ Fin (Nat.card G.edgeSet) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := G.edgeSet)).symm
  let f : V → Fin (Nat.card G.edgeSet) → ℝ := fun v r ↦ if v ∈ (e.symm r).val then 1 else 0
  refine ⟨f, 1, zero_lt_one, fun u v huv ↦ ?_⟩
  have hterm : ∀ r : Fin (Nat.card G.edgeSet),
      f u r * f v r = if (e.symm r).val = s(u, v) then 1 else 0 := fun r ↦ by
    simp only [← Sym2.mem_and_mem_iff huv]
    dsimp only [f]
    split_ifs <;> simp_all
  rw [dotProduct]
  simp_rw [hterm]
  by_cases hadj : G.Adj u v
  · let r₀ : Fin (Nat.card G.edgeSet) := e ⟨s(u, v), hadj⟩
    have huniq : ∀ r : Fin (Nat.card G.edgeSet),
        (if (e.symm r).val = s(u, v) then (1 : ℝ) else 0) = if r = r₀ then 1 else 0 := fun r ↦ by
      have heq : (e.symm r).val = s(u, v) ↔ r = r₀ := by rw [← e.symm_apply_eq, Subtype.ext_iff]
      simp only [heq]
    simp_rw [huniq]
    have hsum : (∑ r : Fin (Nat.card G.edgeSet), if r = r₀ then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single r₀]
      · split_ifs with h
        · rfl
        · exact (h rfl).elim
      · intro r _ hr
        split_ifs with h
        · exact (hr h).elim
        · rfl
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    exact iff_of_true hadj le_rfl
  · have hzero : ∀ r : Fin (Nat.card G.edgeSet),
        (if (e.symm r).val = s(u, v) then (1 : ℝ) else 0) = 0 := fun r ↦ by
      have hne : (e.symm r).val ≠ s(u, v) := fun heq ↦ by
        have hmem := (e.symm r).property
        rw [heq] at hmem
        exact hadj hmem
      simp only [hne, ↓reduceIte]
    simp_rw [hzero]
    simp [hadj]

/-- Every finite simple graph admits a classical Euclidean dot product representation. -/
theorem exists_hasDotProductRep_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.HasDotProductRep k :=
  ⟨Nat.card G.edgeSet, G.hasDotProductRep_card_edgeSet⟩

end ClassicalDPR

/-! ### Dimension invariants (`minTropicalDotProductDim`, `maxTropicalDotProductDim`,
`dotProductDim`) -/

section DimensionInvariants

variable {V W : Type*}

/-- The *min-plus tropical dot product dimension* `G.minTropicalDotProductDim`. -/
@[expose]
noncomputable def minTropicalDotProductDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasMinTropicalDotProductRep k}

lemma minTropicalDotProductDim_def (G : SimpleGraph V) :
    G.minTropicalDotProductDim = sInf {k : ℕ | G.HasMinTropicalDotProductRep k} := rfl

theorem hasMinTropicalDotProductRep_minTropicalDotProductDim [Finite V] (G : SimpleGraph V) :
    G.HasMinTropicalDotProductRep G.minTropicalDotProductDim :=
  Nat.sInf_mem (s := {k : ℕ | G.HasMinTropicalDotProductRep k})
    (exists_hasMinTropicalDotProductRep_of_finite G)

@[simp, grind =]
theorem minTropicalDotProductDim_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.minTropicalDotProductDim ≤ k ↔ G.HasMinTropicalDotProductRep k :=
  ⟨G.hasMinTropicalDotProductRep_minTropicalDotProductDim.mono, fun hk ↦ Nat.sInf_le hk⟩

theorem le_minTropicalDotProductDim_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.minTropicalDotProductDim ↔ ∀ m : ℕ, G.HasMinTropicalDotProductRep m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (minTropicalDotProductDim_le_iff.mpr hm),
    fun h ↦ h _ G.hasMinTropicalDotProductRep_minTropicalDotProductDim⟩

theorem Iso.minTropicalDotProductDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.minTropicalDotProductDim = H.minTropicalDotProductDim := by
  simp only [minTropicalDotProductDim_def, e.hasMinTropicalDotProductRep_iff]

theorem Embedding.minTropicalDotProductDim_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ↪g H) :
    G.minTropicalDotProductDim ≤ H.minTropicalDotProductDim :=
  minTropicalDotProductDim_le_iff.mpr
    (e.hasMinTropicalDotProductRep H.hasMinTropicalDotProductRep_minTropicalDotProductDim)

theorem minTropicalDotProductDim_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).minTropicalDotProductDim ≤ G.minTropicalDotProductDim :=
  (Embedding.induce S).minTropicalDotProductDim_le

theorem minTropicalDotProductDim_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.minTropicalDotProductDim = 0 ↔ G = ⊤ := by
  rw [← Nat.le_zero, minTropicalDotProductDim_le_iff, hasMinTropicalDotProductRep_zero_iff]

@[simp]
theorem minTropicalDotProductDim_top [Finite V] :
    (⊤ : SimpleGraph V).minTropicalDotProductDim = 0 :=
  minTropicalDotProductDim_eq_zero_iff.mpr rfl

/-- The *max-plus tropical dot product dimension* `G.maxTropicalDotProductDim`. -/
@[expose]
noncomputable def maxTropicalDotProductDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasMaxTropicalDotProductRep k}

lemma maxTropicalDotProductDim_def (G : SimpleGraph V) :
    G.maxTropicalDotProductDim = sInf {k : ℕ | G.HasMaxTropicalDotProductRep k} := rfl

theorem hasMaxTropicalDotProductRep_maxTropicalDotProductDim [Finite V] (G : SimpleGraph V) :
    G.HasMaxTropicalDotProductRep G.maxTropicalDotProductDim :=
  Nat.sInf_mem (s := {k : ℕ | G.HasMaxTropicalDotProductRep k})
    (exists_hasMaxTropicalDotProductRep_of_finite G)

@[simp, grind =]
theorem maxTropicalDotProductDim_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.maxTropicalDotProductDim ≤ k ↔ G.HasMaxTropicalDotProductRep k :=
  ⟨G.hasMaxTropicalDotProductRep_maxTropicalDotProductDim.mono, fun hk ↦ Nat.sInf_le hk⟩

theorem le_maxTropicalDotProductDim_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.maxTropicalDotProductDim ↔ ∀ m : ℕ, G.HasMaxTropicalDotProductRep m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (maxTropicalDotProductDim_le_iff.mpr hm),
    fun h ↦ h _ G.hasMaxTropicalDotProductRep_maxTropicalDotProductDim⟩

theorem Iso.maxTropicalDotProductDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.maxTropicalDotProductDim = H.maxTropicalDotProductDim := by
  simp only [maxTropicalDotProductDim_def, e.hasMaxTropicalDotProductRep_iff]

theorem Embedding.maxTropicalDotProductDim_le [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ↪g H) :
    G.maxTropicalDotProductDim ≤ H.maxTropicalDotProductDim :=
  maxTropicalDotProductDim_le_iff.mpr
    (e.hasMaxTropicalDotProductRep H.hasMaxTropicalDotProductRep_maxTropicalDotProductDim)

theorem maxTropicalDotProductDim_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).maxTropicalDotProductDim ≤ G.maxTropicalDotProductDim :=
  (Embedding.induce S).maxTropicalDotProductDim_le

theorem maxTropicalDotProductDim_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.maxTropicalDotProductDim = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, maxTropicalDotProductDim_le_iff, hasMaxTropicalDotProductRep_zero_iff]

@[simp]
theorem maxTropicalDotProductDim_bot [Finite V] :
    (⊥ : SimpleGraph V).maxTropicalDotProductDim = 0 :=
  maxTropicalDotProductDim_eq_zero_iff.mpr rfl

/-- The *classical dot product dimension* `G.dotProductDim`. -/
@[expose]
noncomputable def dotProductDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasDotProductRep k}

lemma dotProductDim_def (G : SimpleGraph V) :
    G.dotProductDim = sInf {k : ℕ | G.HasDotProductRep k} := rfl

theorem hasDotProductRep_dotProductDim [Finite V] (G : SimpleGraph V) :
    G.HasDotProductRep G.dotProductDim :=
  Nat.sInf_mem (s := {k : ℕ | G.HasDotProductRep k}) G.exists_hasDotProductRep_of_finite

@[simp, grind =]
theorem dotProductDim_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.dotProductDim ≤ k ↔ G.HasDotProductRep k :=
  ⟨G.hasDotProductRep_dotProductDim.mono, fun hk ↦ Nat.sInf_le hk⟩

theorem le_dotProductDim_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.dotProductDim ↔ ∀ m : ℕ, G.HasDotProductRep m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (dotProductDim_le_iff.mpr hm),
    fun h ↦ h _ G.hasDotProductRep_dotProductDim⟩

theorem Iso.dotProductDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.dotProductDim = H.dotProductDim := by
  simp only [dotProductDim_def, e.hasDotProductRep_iff]

theorem Embedding.dotProductDim_le [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) : G.dotProductDim ≤ H.dotProductDim :=
  dotProductDim_le_iff.mpr (e.hasDotProductRep H.hasDotProductRep_dotProductDim)

theorem dotProductDim_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).dotProductDim ≤ G.dotProductDim :=
  (Embedding.induce S).dotProductDim_le

theorem dotProductDim_le_card_edgeSet [Finite V] (G : SimpleGraph V) :
    G.dotProductDim ≤ Nat.card G.edgeSet :=
  dotProductDim_le_iff.mpr G.hasDotProductRep_card_edgeSet

theorem dotProductDim_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.dotProductDim = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, dotProductDim_le_iff, hasDotProductRep_zero_iff]

@[simp]
theorem dotProductDim_bot [Finite V] : (⊥ : SimpleGraph V).dotProductDim = 0 :=
  dotProductDim_eq_zero_iff.mpr rfl

end DimensionInvariants

end SimpleGraph
