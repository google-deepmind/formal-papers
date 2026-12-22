module

public import PaperLib.Analysis.AnalyticOMinimality.ExponentialClosure

/-!
# Immediate and Log-Tower Extensions for $\mathbb{R}_{\mathrm{an},\exp,\log}^*$

This module proves the two zero-saturation extension theorems underlying §4 of
van den Dries–Macintyre–Marker (1994), *The elementary theory of restricted analytic fields with
exponentiation* (*Ann. of Math.* 140(1), 183–205):

* `Real.exists_immediate_extension_of_sameCut`: if `b : M` and `b' : N` realize the same order cut
  over an `L_{an,exp,log}^*`-substructure `B ≤ M` (embedded via `f : B ↪ N`) and the
  `L_an^*`-closure `B⟨b⟩` has no new value group elements over `B`, then `f` extends to an
  `L_{an,exp,log}^*`-embedding from some `E ≥ B` containing `b` with `b ↦ b'`.
* `Real.exists_logTower_extension`: given an infinite logarithmic tower `(x k)` in `M` over `B`
  with matching tower `(x' k)` in `N` over `f(B)` realizing the same cuts over `B`, `f` extends to
  an `L_{an,exp,log}^*`-embedding from some `E ≥ B` containing `x 0` with `x 0 ↦ x' 0`.

## Main Declarations

* `Real.exists_immediate_extension_of_sameCut`
* `Real.exists_logTower_extension`
-/

public section

universe w w'

namespace Real

open FirstOrder Language Structure

private noncomputable abbrev L_anStar := realExpansion anStarFamily

private noncomputable abbrev L_expLog := realExpansion anStarExpLogFamily

/-! ### 0. Convex Valuation, Finite Product, and Embedding Utilities -/

private lemma valLt_of_valDominated_left {K : Type*} [LinearOrder K] [Field K]
    [IsStrictOrderedRing K] {x y z : K} (hxy : ValDominated x y) (hyz : ValLt y z) :
    ValLt x z := by
  obtain ⟨k, hk⟩ := hxy
  refine ⟨hyz.1, fun n ↦ ?_⟩
  have h1 : (n : K) * |x| ≤ ((n * k : ℕ) : K) * |y| := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)
  exact h1.trans (hyz.2 (n * k))

private lemma valLt_of_valDominated_right {K : Type*} [LinearOrder K] [Field K]
    [IsStrictOrderedRing K] {x y z : K} (hxy : ValLt x y) (hyz : ValDominated y z) :
    ValLt x z := by
  obtain ⟨k, hk⟩ := hyz
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero] at hk
    exact hxy.1 (abs_eq_zero.mp (le_antisymm hk (abs_nonneg y)))
  have hk_pos : (0 : K) < (k : K) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [Nat.cast_zero, zero_mul] at hk
      exact absurd (abs_eq_zero.mp (le_antisymm hk (abs_nonneg y))) hxy.1
    · exact Nat.cast_pos.mpr hkpos
  refine ⟨hz0, fun n ↦ ?_⟩
  have h1 : (k : K) * ((n : K) * |x|) ≤ (k : K) * |z| := by
    calc (k : K) * ((n : K) * |x|) = ((k * n : ℕ) : K) * |x| := by
          rw [Nat.cast_mul, mul_assoc]
      _ ≤ |y| := hxy.2 (k * n)
      _ ≤ (k : K) * |z| := hk
  exact le_of_mul_le_mul_left h1 hk_pos

private lemma valLt_add {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
    {x y z : K} (hx : ValLt x z) (hy : ValLt y z) : ValLt (x + y) z := by
  refine ⟨hx.1, fun n ↦ ?_⟩
  have h1 : ((2 * n : ℕ) : K) * |x| ≤ |z| := hx.2 (2 * n)
  have h2 : ((2 * n : ℕ) : K) * |y| ≤ |z| := hy.2 (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  have htri : |x + y| ≤ |x| + |y| := abs_add_le x y
  have hmul : (2 : K) * ((n : K) * |x + y|) ≤ (2 : K) * |z| := by
    have hnn : (0 : K) ≤ (n : K) := Nat.cast_nonneg n
    have hle : (n : K) * |x + y| ≤ (n : K) * (|x| + |y|) := mul_le_mul_of_nonneg_left htri hnn
    linarith
  linarith

private lemma valLt_neg_left {K : Type*} [LinearOrder K] [Field K]
    {x y : K} (h : ValLt x y) : ValLt (-x) y := by
  refine ⟨h.1, fun n ↦ ?_⟩
  simpa only [abs_neg] using h.2 n

private lemma valLt_neg_right {K : Type*} [LinearOrder K] [Field K]
    {x y : K} (h : ValLt x y) : ValLt x (-y) := by
  refine ⟨neg_ne_zero.mpr h.1, fun n ↦ ?_⟩
  simpa only [abs_neg] using h.2 n

private lemma valLt_ratCast_mul {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
    {x z : K} (q : ℚ) (h : ValLt x z) : ValLt ((q : K) * x) z := by
  let m : ℕ := Nat.ceil |q|
  have hqm : |(q : K)| ≤ (m : K) := by
    have hcast : ((|q| : ℚ) : K) ≤ ((m : ℚ) : K) := Rat.cast_le.mpr (Nat.le_ceil |q|)
    simpa only [Rat.cast_abs, Rat.cast_natCast] using hcast
  refine ⟨h.1, fun n ↦ ?_⟩
  rw [abs_mul]
  calc (n : K) * (|(q : K)| * |x|) ≤ (n : K) * ((m : K) * |x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqm (abs_nonneg x))
          (Nat.cast_nonneg n)
    _ = ((n * m : ℕ) : K) * |x| := by rw [Nat.cast_mul, mul_assoc]
    _ ≤ |z| := h.2 (n * m)

private lemma valLt_fin_sum {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
    {k : ℕ} {a : Fin k → K} {z : K} (hz : z ≠ 0) (h : ∀ i, ValLt (a i) z) :
    ValLt (∑ i : Fin k, a i) z := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact ⟨hz, fun n ↦ by simp [abs_nonneg]⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    exact valLt_add (h 0) (ih (fun i ↦ h i.succ))

private lemma valLt_of_isBoundedVal_of_isInfiniteVal {K : Type*} [LinearOrder K] [Field K]
    [IsStrictOrderedRing K] {x z : K} (hx : IsBoundedVal x) (hz : IsInfiniteVal z) :
    ValLt x z := by
  obtain ⟨m, hm⟩ := hx
  have hz0 : z ≠ 0 := by
    intro h0
    have h := hz 0
    rw [h0, abs_zero, Nat.cast_zero] at h
    exact lt_irrefl 0 h
  refine ⟨hz0, fun n ↦ ?_⟩
  have h1 : (n : K) * |x| ≤ ((n * m : ℕ) : K) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
  exact h1.trans (hz (n * m)).le

private lemma valLt_sub_pos_iff {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
    {x y : K} (h : ValLt x y) : (x - y < 0 ↔ 0 < y) ∧ (0 < x - y ↔ y < 0) := by
  have h2 := h.2 2
  rw [Nat.cast_ofNat] at h2
  have habs_lt : |x| < |y| := by
    have hypos : 0 < |y| := abs_pos.mpr h.1
    linarith [abs_nonneg x]
  have hbounds := abs_lt.mp habs_lt
  constructor
  · constructor
    · intro hxy
      rcases lt_or_gt_of_ne h.1 with hy | hy
      · rw [abs_of_neg hy] at hbounds
        linarith
      · exact hy
    · intro hy
      rw [abs_of_pos hy] at hbounds
      linarith
  · constructor
    · intro hxy
      rcases lt_or_gt_of_ne h.1 with hy | hy
      · exact hy
      · rw [abs_of_pos hy] at hbounds
        linarith
    · intro hy
      rw [abs_of_neg hy] at hbounds
      linarith

private lemma valAsymp_div_one {K : Type*} [LinearOrder K] [Field K]
    {x y : K} (h : ValAsymp x y) : ValAsymp (x / y) 1 := by
  refine ⟨div_ne_zero h.1 h.2.1, one_ne_zero, ?_⟩
  simpa only [div_one] using h.2.2

private def signed {K : Type*} [Neg K] (b : Bool) (u : K) : K :=
  if b then u else -u

private lemma abs_signed {K : Type*} [AddCommGroup K] [LinearOrder K] (b : Bool) (u : K) :
    |signed b u| = |u| := by
  cases b <;> simp [signed]

private lemma valDominated_signed_left {K : Type*} [LinearOrder K] [Field K]
    (b : Bool) {x y : K} :
    ValDominated (signed b x) y ↔ ValDominated x y := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rwa [abs_signed] at hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rwa [abs_signed]⟩

private lemma valEquiv_signed_left {K : Type*} [LinearOrder K] [Field K]
    (b : Bool) {x y : K} :
    ValEquiv (signed b x) y ↔ ValEquiv x y := by
  constructor
  · rintro ⟨h1, ⟨n, hn⟩⟩
    exact ⟨(valDominated_signed_left b).mp h1, n, by rwa [abs_signed] at hn⟩
  · rintro ⟨h1, ⟨n, hn⟩⟩
    exact ⟨(valDominated_signed_left b).mpr h1, n, by rwa [abs_signed]⟩

section AnStarEmbeddingHelpers

variable {M : Type w} {N : Type w'}
  [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M]
  [anStarToExpLog.IsExpansionOn M]
  [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion anStarExpLogFamily).Structure N]
  [(realExpansion anStarExpLogFamily).OrderedStructure N]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N]
  [anStarToExpLog.IsExpansionOn N]

private lemma with_anStar_pair {P : Prop}
    (h : [L_anStar.OrderedStructure M] → [RealExpansionField anStarFamily M] →
      [M ⊨ (realExpansionTheory anStarFamily).universalConsequences] →
      [L_anStar.OrderedStructure N] → [RealExpansionField anStarFamily N] →
      [N ⊨ (realExpansionTheory anStarFamily).universalConsequences] → P) : P := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hOrdN : L_anStar.OrderedStructure N := orderedStructure_anStar_of_expLog
  exact @h hOrdM (realExpansionField_anStar_of_expLog (M := M))
    models_anStar_universal_of_expLog hOrdN
    (realExpansionField_anStar_of_expLog (M := N)) models_anStar_universal_of_expLog

private lemma substructure_natCast_mem_anStar (D : L_anStar.Substructure M) (n : ℕ) :
    (n : M) ∈ D := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUM : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have h := substructure_ratCast_mem D (n : ℚ)
  simpa only [Rat.cast_natCast] using h

private lemma embedding_map_natCast_anStar {D : L_anStar.Substructure M}
    (f : D ↪[L_anStar] N) (n : ℕ) :
    f ⟨(n : M), substructure_natCast_mem_anStar D n⟩ = (n : N) := by
  refine with_anStar_pair (M := M) (N := N) ?_
  intro _ _ _ _ _ _
  have hsub : (⟨(n : M), substructure_natCast_mem_anStar D n⟩ : D) =
      ⟨dmmEmbed anStarFamily M (n : ℝ), substructure_realEmbed_mem D (n : ℝ)⟩ :=
    Subtype.ext (realEmbed_natCast (F := anStarFamily) (M := M) n).symm
  rw [hsub, embedding_map_realEmbed f (n : ℝ), realEmbed_natCast]

private lemma embedding_map_ratCast_anStar {D : L_anStar.Substructure M}
    (f : D ↪[L_anStar] N) (q : ℚ) (hq : (q : M) ∈ D) :
    f ⟨(q : M), hq⟩ = (q : N) := by
  refine with_anStar_pair (M := M) (N := N) ?_
  intro _ _ _ _ _ _
  have hsub : (⟨(q : M), hq⟩ : D) =
      ⟨dmmEmbed anStarFamily M (q : ℝ), substructure_realEmbed_mem D (q : ℝ)⟩ :=
    Subtype.ext (realEmbed_ratCast (F := anStarFamily) (M := M) q).symm
  rw [hsub, embedding_map_realEmbed f (q : ℝ), realEmbed_ratCast]

omit [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] in
private lemma substructure_fin_prod_mem_anStar (D : L_anStar.Substructure M)
    {k : ℕ} (u : Fin k → M) (hu : ∀ i, u i ∈ D) :
    (∏ i : Fin k, u i) ∈ D := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact substructure_one_mem D
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact substructure_mul_mem D (hu 0) (ih (fun i ↦ u i.succ) (fun i ↦ hu i.succ))

omit [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] in
private lemma embedding_map_fin_prod_anStar {D : L_anStar.Substructure M}
    (f : D ↪[L_anStar] N) {k : ℕ} (u : Fin k → D)
    (hmem : (∏ i : Fin k, (u i : M)) ∈ D) :
    f ⟨∏ i : Fin k, (u i : M), hmem⟩ = ∏ i : Fin k, f (u i) := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hOrdN : L_anStar.OrderedStructure N := orderedStructure_anStar_of_expLog
  have hRefN : RealExpansionField anStarFamily N := realExpansionField_anStar_of_expLog (M := N)
  induction k with
  | zero =>
    have hsub : (⟨∏ i : Fin 0, (u i : M), hmem⟩ : D) = ⟨1, substructure_one_mem D⟩ :=
      Subtype.ext (Fin.prod_univ_zero fun i ↦ (u i : M))
    rw [hsub, embedding_map_one f, Fin.prod_univ_zero]
  | succ m ih =>
    have htail : (∏ i : Fin m, (u i.succ : M)) ∈ D :=
      substructure_fin_prod_mem_anStar D (fun i ↦ (u i.succ : M)) (fun i ↦ (u i.succ).property)
    have hsub : (⟨∏ i : Fin (m + 1), (u i : M), hmem⟩ : D) =
        ⟨(u 0 : M) * (∏ i : Fin m, (u i.succ : M)),
          substructure_mul_mem D (u 0).property htail⟩ :=
      Subtype.ext (Fin.prod_univ_succ fun i ↦ (u i : M))
    rw [hsub, embedding_map_mul f (u 0) ⟨_, htail⟩, ih (fun i ↦ u i.succ) htail, Fin.prod_univ_succ]

omit [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] in
private lemma substructure_fin_sum_mem_anStar (D : L_anStar.Substructure M)
    {k : ℕ} (u : Fin k → M) (hu : ∀ i, u i ∈ D) :
    (∑ i : Fin k, u i) ∈ D := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  induction k with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact substructure_zero_mem D
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    exact substructure_add_mem D (hu 0) (ih (fun i ↦ u i.succ) (fun i ↦ hu i.succ))

omit [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences] in
private lemma embedding_map_fin_sum_anStar {D : L_anStar.Substructure M}
    (f : D ↪[L_anStar] N) {k : ℕ} (u : Fin k → D)
    (hmem : (∑ i : Fin k, (u i : M)) ∈ D) :
    f ⟨∑ i : Fin k, (u i : M), hmem⟩ = ∑ i : Fin k, f (u i) := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hOrdN : L_anStar.OrderedStructure N := orderedStructure_anStar_of_expLog
  have hRefN : RealExpansionField anStarFamily N := realExpansionField_anStar_of_expLog (M := N)
  induction k with
  | zero =>
    have hsub : (⟨∑ i : Fin 0, (u i : M), hmem⟩ : D) = ⟨0, substructure_zero_mem D⟩ :=
      Subtype.ext (Fin.sum_univ_zero fun i ↦ (u i : M))
    rw [hsub, embedding_map_zero f, Fin.sum_univ_zero]
  | succ m ih =>
    have htail : (∑ i : Fin m, (u i.succ : M)) ∈ D :=
      substructure_fin_sum_mem_anStar D (fun i ↦ (u i.succ : M)) (fun i ↦ (u i.succ).property)
    have hsub : (⟨∑ i : Fin (m + 1), (u i : M), hmem⟩ : D) =
        ⟨(u 0 : M) + (∑ i : Fin m, (u i.succ : M)),
          substructure_add_mem D (u 0).property htail⟩ :=
      Subtype.ext (Fin.sum_univ_succ fun i ↦ (u i : M))
    rw [hsub, embedding_map_add f (u 0) ⟨_, htail⟩, ih (fun i ↦ u i.succ) htail, Fin.sum_univ_succ]

private lemma embedding_preserves_valAsymp_anStar {D : L_anStar.Substructure M}
    (f : D ↪[L_anStar] N) {a b : D} (h : ValAsymp (a : M) (b : M)) :
    ValAsymp (f a) (f b) := by
  refine with_anStar_pair (M := M) (N := N) ?_
  intro _ _ _ _ _ _
  have hfa0 : f a ≠ 0 := fun h0 ↦ h.1 (by
    rw [← embedding_map_zero f] at h0
    exact congrArg (Subtype.val : D → M) (f.injective h0))
  have hfb0 : f b ≠ 0 := fun h0 ↦ h.2.1 (by
    rw [← embedding_map_zero f] at h0
    exact congrArg (Subtype.val : D → M) (f.injective h0))
  refine ⟨hfa0, hfb0, fun n hn ↦ ?_⟩
  have hleM : (n : M) * |(a : M) / (b : M) - 1| ≤ 1 := h.2.2 n hn
  have hdiv : (a : M) / (b : M) ∈ D :=
      substructure_div_mem anStarFamily_inv_mem D a.property b.property
  have hsub : (a : M) / (b : M) - 1 ∈ D := substructure_sub_mem D hdiv (substructure_one_mem D)
  have habs : |(a : M) / (b : M) - 1| ∈ D := substructure_abs_mem D hsub
  have hnD : (n : M) ∈ D := substructure_natCast_mem_anStar D n
  let t : D := ⟨(n : M) * |(a : M) / (b : M) - 1|, substructure_mul_mem D hnD habs⟩
  have hft : f t = (n : N) * |f a / f b - 1| := by
    have h1 := embedding_map_mul f ⟨(n : M), hnD⟩ ⟨|(a : M) / (b : M) - 1|, habs⟩
    have h2 := embedding_map_abs f ⟨(a : M) / (b : M) - 1, hsub⟩
    have h3 := embedding_map_sub f ⟨(a : M) / (b : M), hdiv⟩ ⟨1, substructure_one_mem D⟩
    have h4 := embedding_map_div anStarFamily_inv_mem f a b
    rw [h1, embedding_map_natCast_anStar f n, h2, h3, h4, embedding_map_one f]
  have hleN := (embedding_le_iff f t ⟨1, substructure_one_mem D⟩).mpr hleM
  rwa [hft, embedding_map_one f] at hleN

omit [(realExpansion anStarFamily).Structure M] [anStarToExpLog.IsExpansionOn M] in
private lemma logM_fin_prod {k : ℕ} (u : Fin k → M) (hu : ∀ i, 0 < u i) :
    logM (∏ i : Fin k, u i) = ∑ i : Fin k, logM (u i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
      logM_mul (hu 0) (Finset.prod_pos fun i _ ↦ hu i.succ),
      ih (fun i ↦ u i.succ) (fun i ↦ hu i.succ)]

omit [(realExpansion anStarFamily).Structure N] [anStarToExpLog.IsExpansionOn N] in
private lemma logM_fin_prod_N {k : ℕ} (u : Fin k → N) (hu : ∀ i, 0 < u i) :
    logM (∏ i : Fin k, u i) = ∑ i : Fin k, logM (u i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
      logM_mul (hu 0) (Finset.prod_pos fun i _ ↦ hu i.succ),
      ih (fun i ↦ u i.succ) (fun i ↦ hu i.succ)]

end AnStarEmbeddingHelpers

/-! ### 1. Immediate Extension of Same-Cut Adjunctions -/

section ImmediateAndTower

variable {M : Type w} {N : Type w'}
  [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M]
  [anStarToExpLog.IsExpansionOn M]
  [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion anStarExpLogFamily).Structure N]
  [(realExpansion anStarExpLogFamily).OrderedStructure N]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N]
  [anStarToExpLog.IsExpansionOn N]

private lemma with_anStar_models_pair {P : Prop}
    (h : [L_anStar.OrderedStructure M] → [RealExpansionField anStarFamily M] →
      [M ⊨ (realExpansionTheory anStarFamily).universalConsequences] →
      [M ⊨ realExpansionTheory anStarFamily] →
      [L_anStar.OrderedStructure N] → [RealExpansionField anStarFamily N] →
      [N ⊨ (realExpansionTheory anStarFamily).universalConsequences] →
      [N ⊨ realExpansionTheory anStarFamily] → P) : P := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hOrdN : L_anStar.OrderedStructure N := orderedStructure_anStar_of_expLog
  exact @h hOrdM (realExpansionField_anStar_of_expLog (M := M))
    models_anStar_universal_of_expLog models_anStar_of_expLog hOrdN
    (realExpansionField_anStar_of_expLog (M := N)) models_anStar_universal_of_expLog
    models_anStar_of_expLog

/-- **Immediate Same-Cut Extension Theorem**: if `b : M` and `b' : N` realize the same order cut
over an `L_{an,exp,log}^*`-substructure `B ≤ M` (embedded via `f : B ↪ N`) and every nonzero
element of `Substructure.closure L_an^* (↑B ∪ {b})` has valuation in `B`, then `f` extends to an
`L_{an,exp,log}^*`-embedding from some `E ≥ B` containing `b` and sending `b ↦ b'`. -/
theorem exists_immediate_extension_of_sameCut
    (B : (realExpansion anStarExpLogFamily).Substructure M)
    (f : B ↪[realExpansion anStarExpLogFamily] N)
    {b : M} {b' : N}
    (hcut_lt : ∀ a : B, (a : M) < b ↔ f a < b')
    (hcut_gt : ∀ a : B, b < (a : M) ↔ b' < f a)
    (hval : ∀ y ∈ Substructure.closure (realExpansion anStarFamily) ((B : Set M) ∪ {b}),
      y ≠ 0 → HasValIn (B : Set M) y) :
    ∃ (E : (realExpansion anStarExpLogFamily).Substructure M)
      (g : E ↪[realExpansion anStarExpLogFamily] N)
      (hBE : B ≤ E) (hbE : b ∈ E),
      (∀ a : B, g ⟨(a : M), hBE a.property⟩ = f a) ∧ g ⟨b, hbE⟩ = b' := by
  refine with_anStar_models_pair (M := M) (N := N) ?_
  intro _ _ _ _ _ _ _ _
  let B₀ : L_anStar.Substructure M := substructureReduct B
  let f₀ : B₀ ↪[L_anStar] N := embeddingReduct f
  have hlt₀ : ∀ a : B₀, (a : M) < b ↔ f₀ a < b' := fun a ↦ hcut_lt ⟨a.val, a.property⟩
  have hgt₀ : ∀ a : B₀, b < (a : M) ↔ b' < f₀ a := fun a ↦ hcut_gt ⟨a.val, a.property⟩
  obtain ⟨h₁, hh₁B, hh₁b⟩ := exists_embedding_adj_of_sameCut_anStar B₀ f₀ hlt₀ hgt₀
  let D : L_anStar.Substructure M := Substructure.closure L_anStar ((B₀ : Set M) ∪ {b})
  have hBD : (B : Set M) ⊆ (D : Set M) := fun x hx ↦ Substructure.subset_closure (Or.inl hx)
  have hDlog : ∀ y ∈ D, logM y ∈ D := by
    intro y hy
    rcases le_or_gt y 0 with hy_np | hy_pos
    · rw [logM_of_nonpos hy_np]; exact substructure_zero_mem D
    · obtain ⟨c, hcB₀, hc0, hasymp⟩ :=
        (hasValIn_iff_exists_valAsymp B₀).mp (hval y hy hy_pos.ne')
      have hc_pos : 0 < c := valAsymp_same_sign (valAsymp_symm hasymp) hy_pos
      have hcD : c ∈ D := hBD hcB₀
      let u : M := y / c
      have hu_pos : 0 < u := div_pos hy_pos hc_pos
      have huD : u ∈ D := substructure_div_mem anStarFamily_inv_mem D hy hcD
      have hu1 : ValAsymp u 1 := valAsymp_div_one hasymp
      have hlog_c : logM c ∈ D := hBD (substructure_logM_mem B hcB₀)
      have hlog_u : logM u ∈ D := substructure_logM_mem_of_valAsymp_one D huD hu1
      have hdecomp : logM y = logM c + logM u := by
        rw [← logM_mul hc_pos hu_pos]
        dsimp only [u]
        rw [mul_div_cancel₀ y hc_pos.ne']
      rw [hdecomp]
      exact substructure_add_mem D hlog_c hlog_u
  have hh₁log : ∀ (y : D) (hy : logM (y : M) ∈ D), h₁ ⟨logM (y : M), hy⟩ = logM (h₁ y) := by
    intro y hy
    rcases le_or_gt (y : M) 0 with hy_np | hy_pos
    · have hfy_np : h₁ y ≤ 0 := by
        rw [← embedding_map_zero h₁]
        exact (embedding_le_iff h₁ y ⟨0, substructure_zero_mem D⟩).mpr hy_np
      rw [logM_of_nonpos hfy_np]
      have hsub : (⟨logM (y : M), hy⟩ : D) = ⟨0, substructure_zero_mem D⟩ :=
        Subtype.ext (logM_of_nonpos hy_np)
      rw [hsub, embedding_map_zero h₁]
    · obtain ⟨c, hcB₀, hc0, hasymp⟩ :=
        (hasValIn_iff_exists_valAsymp B₀).mp (hval (y : M) y.property hy_pos.ne')
      have hc_pos : 0 < c := valAsymp_same_sign (valAsymp_symm hasymp) hy_pos
      have hcD : c ∈ D := hBD hcB₀
      let cB : B := ⟨c, hcB₀⟩
      let u : M := (y : M) / c
      have hu_pos : 0 < u := div_pos hy_pos hc_pos
      have huD : u ∈ D := substructure_div_mem anStarFamily_inv_mem D y.property hcD
      have hu1 : ValAsymp u 1 := valAsymp_div_one hasymp
      have hlog_cB : logM c ∈ B := substructure_logM_mem B hcB₀
      have hlog_cD : logM c ∈ D := hBD hlog_cB
      have hlog_uD : logM u ∈ D := substructure_logM_mem_of_valAsymp_one D huD hu1
      have hdecomp : logM (y : M) = logM c + logM u := by
        rw [← logM_mul hc_pos hu_pos]
        dsimp only [u]
        rw [mul_div_cancel₀ (y : M) hc_pos.ne']
      have hsub : (⟨logM (y : M), hy⟩ : D) =
          ⟨logM c + logM u, substructure_add_mem D hlog_cD hlog_uD⟩ := Subtype.ext hdecomp
      rw [hsub, embedding_map_add h₁ ⟨logM c, hlog_cD⟩ ⟨logM u, hlog_uD⟩]
      have hmap_logc : h₁ ⟨logM c, hlog_cD⟩ = logM (h₁ ⟨c, hcD⟩) := by
        have h1 := hh₁B ⟨logM c, hlog_cB⟩
        have h2 := hh₁B ⟨c, hcB₀⟩
        have h3 := embedding_map_logM f cB
        simpa only [f₀, embeddingReduct_apply] using h1.trans (h3.trans (congrArg logM h2.symm))
      have hmap_logu : h₁ ⟨logM u, hlog_uD⟩ = logM (h₁ ⟨u, huD⟩) :=
        embedding_map_logM_of_valAsymp_one h₁ (u := ⟨u, huD⟩) hu1 hlog_uD
      rw [hmap_logc, hmap_logu]
      have hfc_pos : 0 < h₁ ⟨c, hcD⟩ := by
        rw [← embedding_map_zero h₁]
        exact (embedding_lt_iff h₁ ⟨0, substructure_zero_mem D⟩ ⟨c, hcD⟩).mpr hc_pos
      have hfu_pos : 0 < h₁ ⟨u, huD⟩ := by
        rw [← embedding_map_zero h₁]
        exact (embedding_lt_iff h₁ ⟨0, substructure_zero_mem D⟩ ⟨u, huD⟩).mpr hu_pos
      rw [← logM_mul hfc_pos hfu_pos]
      have hmul : h₁ ⟨c, hcD⟩ * h₁ ⟨u, huD⟩ = h₁ y := by
        rw [← embedding_map_mul h₁ ⟨c, hcD⟩ ⟨u, huD⟩]
        exact congrArg h₁ (Subtype.ext (mul_div_cancel₀ (y : M) hc_pos.ne'))
      rw [hmul]
  obtain ⟨E, g, hDE, hgD⟩ := exists_expClosed_embedding_extension D h₁ hDlog hh₁log
  have hBE : B ≤ E := hBD.trans hDE
  have hbE : b ∈ E := hDE (Substructure.subset_closure (Or.inr rfl))
  refine ⟨E, g, hBE, hbE, fun a ↦ ?_, ?_⟩
  · have h1 := hgD ⟨(a : M), hBD a.property⟩
    have h2 := hh₁B ⟨(a : M), a.property⟩
    exact h1.trans h2
  · exact (hgD ⟨b, Substructure.subset_closure (Or.inr rfl)⟩).trans hh₁b

/-! ### 2. Log-Tower Valuation Analysis and Fundamental Lemma 2 -/

private lemma tower_valDominated_add_signed {K : Type*} [LinearOrder K] [Field K]
    [IsStrictOrderedRing K] [L_expLog.Structure K] [L_expLog.OrderedStructure K]
    [RealExpansionField anStarExpLogFamily K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    (A : L_expLog.Substructure K) {u e : K} (he : e ∈ A) (hu : ¬ HasValIn (A : Set K) u)
    (b : Bool) :
    ValDominated u (e + signed b u) := by
  by_contra hnot
  have hnot_s : ¬ ValDominated (signed b u) (e + signed b u) :=
    fun h ↦ hnot ((valDominated_signed_left b).mp h)
  have hlt : ValLt (e + signed b u) (signed b u) := by
    rcases valEquiv_or_valLt (e + signed b u) (signed b u) with hveq | hlt | hlt
    · exact absurd hveq.2 hnot_s
    · exact hlt
    · exact absurd (valLt_iff_dominated_not_dominated.mp hlt).1 hnot_s
  have hneg : ValLt (-(e + signed b u)) (signed b u) := valLt_neg_left hlt
  have hasymp : ValAsymp (-e) (signed b u) := by
    have h1 := valAsymp_add_of_valLt hneg
    have heq : signed b u + -(e + signed b u) = -e := by ring
    rwa [heq] at h1
  have hveq : ValEquiv u (-e) :=
    (valEquiv_signed_left b).mp (valEquiv_symm (valAsymp_valEquiv hasymp))
  exact hu ⟨-e, substructure_neg_mem A he, hasymp.1, hveq⟩

private lemma tower_valLt_succ {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
    [L_expLog.Structure K] [L_expLog.OrderedStructure K]
    [RealExpansionField anStarExpLogFamily K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    (A : L_expLog.Substructure K) (y : ℕ → K) (c : ℕ → A) (s : ℕ → Bool)
    (hy_pos : ∀ k, 0 < y k)
    (hy_notVal : ∀ k, ¬ HasValIn (A : Set K) (y k))
    (hy_inf : ∀ k, IsInfiniteVal (y (k + 1)))
    (hy_rec : ∀ k, logM (y k) = (c k : K) + signed (s k) (y (k + 1)))
    (k : ℕ) :
    ValLt (y (k + 2)) (y (k + 1)) := by
  have hdom : ValDominated (y (k + 2)) (logM (y (k + 1))) := by
    rw [hy_rec (k + 1)]
    exact tower_valDominated_add_signed A (c (k + 1)).property (hy_notVal (k + 2)) (s (k + 1))
  have hlog : ValLt (logM (y (k + 1))) (y (k + 1)) := by
    have h := valLt_logM_rpowM_of_isInfiniteVal (hy_pos (k + 1)) (hy_inf k) zero_lt_one
    rwa [rpowM_one anStarExpLogFamily_root_mem (hy_pos (k + 1))] at h
  exact valLt_of_valDominated_left hdom hlog

private lemma tower_valDominated_of_le {K : Type*} [LinearOrder K] [Field K]
    [IsStrictOrderedRing K] [L_expLog.Structure K] [L_expLog.OrderedStructure K]
    [RealExpansionField anStarExpLogFamily K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    (A : L_expLog.Substructure K) (y : ℕ → K) (c : ℕ → A) (s : ℕ → Bool)
    (hy_pos : ∀ k, 0 < y k)
    (hy_notVal : ∀ k, ¬ HasValIn (A : Set K) (y k))
    (hy_inf : ∀ k, IsInfiniteVal (y (k + 1)))
    (hy_rec : ∀ k, logM (y k) = (c k : K) + signed (s k) (y (k + 1)))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ValDominated (y j) (y i) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction t with
  | zero => simp [valDominated_refl]
  | succ t ih =>
    have hstep : ValLt (y (i + t + 1)) (y (i + t)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
      have heq1 : i + t + 1 = (k + t) + 2 := by omega
      have heq2 : i + t = (k + t) + 1 := by omega
      rw [heq1, heq2]
      exact tower_valLt_succ A y c s hy_pos hy_notVal hy_inf hy_rec (k + t)
    have hdom_step : ValDominated (y (i + t + 1)) (y (i + t)) :=
      (valLt_iff_dominated_not_dominated.mp hstep).1
    exact valDominated_trans hdom_step (ih (by omega))

private lemma tower_valLt_logM_of_le {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
    [L_expLog.Structure K] [L_expLog.OrderedStructure K]
    [RealExpansionField anStarExpLogFamily K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    (A : L_expLog.Substructure K) (y : ℕ → K) (c : ℕ → A) (s : ℕ → Bool)
    (hy_pos : ∀ k, 0 < y k)
    (hy_notVal : ∀ k, ¬ HasValIn (A : Set K) (y k))
    (hy_inf : ∀ k, IsInfiniteVal (y (k + 1)))
    (hy_rec : ∀ k, logM (y k) = (c k : K) + signed (s k) (y (k + 1)))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ValLt (logM (y j)) (y i) := by
  have hj1 : 1 ≤ j := hi.trans hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
  have hjk : j = k + 1 := by omega
  have hlog_j : ValLt (logM (y j)) (y j) := by
    rw [hjk]
    have h := valLt_logM_rpowM_of_isInfiniteVal (hy_pos (k + 1)) (hy_inf k) zero_lt_one
    rwa [rpowM_one anStarExpLogFamily_root_mem (hy_pos (k + 1))] at h
  exact valLt_of_valDominated_right hlog_j
    (tower_valDominated_of_le A y c s hy_pos hy_notVal hy_inf hy_rec hi hij)

private lemma tower_valLt_linearComb {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
    [L_expLog.Structure K] [L_expLog.OrderedStructure K]
    [RealExpansionField anStarExpLogFamily K]
    [K ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    (A : L_expLog.Substructure K) (y : ℕ → K) (c : ℕ → A) (s : ℕ → Bool)
    (hy_pos : ∀ k, 0 < y k)
    (hy_notVal : ∀ k, ¬ HasValIn (A : Set K) (y k))
    (hy_inf : ∀ k, IsInfiniteVal (y (k + 1)))
    (hy_rec : ∀ k, logM (y k) = (c k : K) + signed (s k) (y (k + 1)))
    {m r : ℕ} (hrm : r + 1 ≤ m) (q : Fin (r + 1) → ℚ) {ε e : K}
    (hε : IsBoundedVal ε) (he : e ∈ A) (b : Bool) :
    ValLt ((∑ t : Fin (r + 1), (q t : K) * logM (y (m - t.val))) + ε)
      (e + signed b (y (m - r))) := by
  let i : ℕ := m - r
  have hi1 : 1 ≤ i := by omega
  have hyi_inf : IsInfiniteVal (y i) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi1
    have hik : i = k + 1 := by omega
    rw [hik]; exact hy_inf k
  have hsum : ValLt (∑ t : Fin (r + 1), (q t : K) * logM (y (m - t.val))) (y i) := by
    refine valLt_fin_sum (hy_pos i).ne' fun t ↦ ?_
    have hle : i ≤ m - t.val := by omega
    exact valLt_ratCast_mul (q t)
      (tower_valLt_logM_of_le A y c s hy_pos hy_notVal hy_inf hy_rec hi1 hle)
  have hεlt : ValLt ε (y i) := valLt_of_isBoundedVal_of_isInfiniteVal hε hyi_inf
  have hlhs : ValLt ((∑ t : Fin (r + 1), (q t : K) * logM (y (m - t.val))) + ε) (y i) :=
    valLt_add hsum hεlt
  have hdom : ValDominated (y i) (e + signed b (y i)) :=
    tower_valDominated_add_signed A he (hy_notVal i) b
  exact valLt_of_valDominated_right hlhs hdom

private lemma valAsymp_of_not_hasValIn_adj
    (D : L_anStar.Substructure M) {z y : M}
    (hz_pos : 0 < z) (hz_notVal : ¬ HasValIn (D : Set M) z)
    (hy : y ∈ Substructure.closure L_anStar ((D : Set M) ∪ {z}))
    (hy0 : y ≠ 0) :
    ∃ c₀ ∈ D, c₀ ≠ 0 ∧ ∃ q₀ : ℚ,
      ValAsymp y (c₀ * rpowM anStarFamily anStarFamily_root_mem z q₀) := by
  have hOrdM : L_anStar.OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUM : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hModM : M ⊨ realExpansionTheory anStarFamily := models_anStar_of_expLog
  by_cases hval : HasValIn (D : Set M) y
  · obtain ⟨c₀, hc₀D, hc₀0, hasymp⟩ := (hasValIn_iff_exists_valAsymp D).mp hval
    refine ⟨c₀, hc₀D, hc₀0, 0, ?_⟩
    rwa [rpowM_zero anStarFamily_root_mem hz_pos, mul_one]
  · obtain ⟨d₀, hd₀D, c₀, hc₀D, hc₀0, q₀, _, hd₀Not, hasymp⟩ :=
      valuationProperty_anStar D hy hy0 hval
    have hzd : ValAsymp |z - d₀| z := by
      by_cases hd0 : d₀ = 0
      · rw [hd0, sub_zero, abs_of_pos hz_pos]
        exact valAsymp_refl hz_pos.ne'
      · rcases valEquiv_or_valLt z d₀ with hveq | hlt | hlt
        · exact absurd ⟨d₀, hd₀D, hd0, hveq⟩ hz_notVal
        · have hneg := valLt_neg_right hlt
          have ha : ValAsymp (-d₀ + z) (-d₀) := valAsymp_add_of_valLt hneg
          have heq : -d₀ + z = z - d₀ := by ring
          rw [heq] at ha
          exact absurd ⟨-d₀, substructure_neg_mem D hd₀D, neg_ne_zero.mpr hd0,
            valAsymp_valEquiv ha⟩ hd₀Not
        · have ha : ValAsymp (z + -d₀) z := valAsymp_add_of_valLt (valLt_neg_left hlt)
          have heq : z + -d₀ = z - d₀ := by ring
          rw [heq] at ha
          have hpos : 0 < z - d₀ := valAsymp_same_sign ha hz_pos
          rwa [abs_of_pos hpos]
    have hrp := valAsymp_rpowM anStarFamily_root_mem
      (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ by
        rw [h] at hz_notVal
        exact hz_notVal ⟨d₀, hd₀D, h ▸ hz_pos.ne', valEquiv_refl d₀⟩)) hz_pos hzd q₀
    exact ⟨c₀, hc₀D, hc₀0, q₀, valAsymp_trans hasymp (valAsymp_mul (valAsymp_refl hc₀0) hrp)⟩

/-- Range substructure of an `L_{an,exp,log}^*`-embedding `f : B ↪ N`. -/
private noncomputable def rangeSubstructure
    (B : L_expLog.Substructure M) (f : B ↪[L_expLog] N) :
    L_expLog.Substructure N where
  carrier := Set.range f
  fun_mem {n} fn x hx := by
    let a : Fin n → B := fun i ↦ (hx i).choose
    have ha : ∀ i, f (a i) = x i := fun i ↦ (hx i).choose_spec
    refine ⟨funMap (L := L_expLog) fn a, ?_⟩
    rw [f.map_fun fn a]
    exact congrArg (funMap (L := L_expLog) fn) (funext ha)

/-- **Log-Tower Extension Theorem (Fundamental Lemma 2)**
(van den Dries–Macintyre–Marker 1994, §4): given ordered-field models `M, N` of
`(realExpansionTheory anStarExpLogFamily).universalConsequences`, a substructure `B ≤ M` with
embedding `f : B ↪ N`, and matching infinite logarithmic towers `(x k)` in `M` and `(x' k)` in `N`
realizing the same order cuts over `B`, there exist an `L_{an,exp,log}^*`-substructure `E ≥ B`
containing `x 0` and an embedding `g : E ↪ N` extending `f` with `g (x 0) = x' 0`. -/
theorem exists_logTower_extension
    (B : (realExpansion anStarExpLogFamily).Substructure M)
    (f : B ↪[realExpansion anStarExpLogFamily] N)
    (x : ℕ → M) (x' : ℕ → N) (d : ℕ → B) (s : ℕ → Bool)
    (hx_pos : ∀ k, 0 < x k)
    (hx'_pos : ∀ k, 0 < x' k)
    (hx_notVal : ∀ k, ¬ HasValIn (B : Set M) (x k))
    (hx_inf : ∀ k, IsInfiniteVal (x (k + 1)))
    (hx_rec : ∀ k, logM (x k) = (d k : M) + (if s k then x (k + 1) else -(x (k + 1))))
    (hx'_rec : ∀ k, logM (x' k) = f (d k) + (if s k then x' (k + 1) else -(x' (k + 1))))
    (hcut_lt : ∀ k (a : B), (a : M) < x k ↔ f a < x' k)
    (hcut_gt : ∀ k (a : B), x k < (a : M) ↔ x' k < f a) :
    ∃ (E : (realExpansion anStarExpLogFamily).Substructure M)
      (g : E ↪[realExpansion anStarExpLogFamily] N)
      (hBE : B ≤ E) (hx0 : x 0 ∈ E),
      (∀ a : B, g ⟨(a : M), hBE a.property⟩ = f a) ∧ g ⟨x 0, hx0⟩ = x' 0 := by
  refine with_anStar_models_pair (M := M) (N := N) ?_
  intro _ _ _ _ _ _ _ _
  let B₀ : L_anStar.Substructure M := substructureReduct B
  let f₀ : B₀ ↪[L_anStar] N := embeddingReduct f
  let B' : L_expLog.Substructure N := rangeSubstructure B f
  let d' : ℕ → B' := fun k ↦ ⟨f (d k), ⟨d k, rfl⟩⟩
  have hx_rec_s : ∀ k, logM (x k) = (d k : M) + signed (s k) (x (k + 1)) := hx_rec
  have hx'_rec_s : ∀ k, logM (x' k) = (d' k : N) + signed (s k) (x' (k + 1)) := hx'_rec
  have hx'_inf : ∀ k, IsInfiniteVal (x' (k + 1)) := by
    intro k n
    have hnM : (n : M) ∈ B := by
      have h := substructure_ratCast_mem B (n : ℚ)
      simpa only [Rat.cast_natCast] using h
    have hltM : (n : M) < x (k + 1) := by
      have h := hx_inf k n
      rwa [abs_of_pos (hx_pos (k + 1))] at h
    have hltN : f ⟨(n : M), hnM⟩ < x' (k + 1) := (hcut_lt (k + 1) ⟨(n : M), hnM⟩).mp hltM
    have hfn : f ⟨(n : M), hnM⟩ = (n : N) :=
      embedding_map_natCast_anStar f₀ n
    rw [abs_of_pos (hx'_pos (k + 1)), ← hfn]
    exact hltN
  have hx'_notVal : ∀ k, ¬ HasValIn (B' : Set N) (x' k) := by
    intro k ⟨y, hyB', hfa0, hveq⟩
    obtain ⟨a, rfl⟩ := hyB'
    have ha0 : (a : M) ≠ 0 := fun h0 ↦ hfa0 (by
      have hsub : a = ⟨0, substructure_zero_mem B⟩ := Subtype.ext h0
      rw [hsub, embedding_map_zero f])
    have habs_pos : 0 < |(a : M)| := abs_pos.mpr ha0
    let aPos : B := ⟨|(a : M)|, substructure_abs_mem B a.property⟩
    have hfaPos : f aPos = |f a| := embedding_map_abs f a
    have hfaPos_pos : 0 < f aPos := by rw [hfaPos]; exact abs_pos.mpr hfa0
    obtain ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩ := hveq
    rw [abs_of_pos (hx'_pos k), ← hfaPos] at hn₁ hn₂
    let m₁ : ℕ := n₁ + 1
    let m₂ : ℕ := n₂ + 1
    have hm₁_mem : (m₁ : M) ∈ B := substructure_natCast_mem_anStar B₀ m₁
    have hm₂_mem : (m₂ : M) ∈ B := substructure_natCast_mem_anStar B₀ m₂
    have hm₂_posM : (0 : M) < (m₂ : M) := Nat.cast_pos.mpr (Nat.succ_pos n₂)
    have hm₂_posN : (0 : N) < (m₂ : N) := Nat.cast_pos.mpr (Nat.succ_pos n₂)
    have hhiN : x' k < f ⟨(m₁ : M) * (aPos : M), substructure_mul_mem B hm₁_mem aPos.property⟩ := by
      have hmul := embedding_map_mul f ⟨(m₁ : M), hm₁_mem⟩ aPos
      have hfm₁ : f ⟨(m₁ : M), hm₁_mem⟩ = (m₁ : N) := embedding_map_natCast_anStar f₀ m₁
      rw [hmul, hfm₁]
      have hlt : (n₁ : N) * f aPos < (m₁ : N) * f aPos :=
        mul_lt_mul_of_pos_right (by dsimp only [m₁]; norm_cast; omega) hfaPos_pos
      exact hn₁.trans_lt hlt
    have hloN : f ⟨(aPos : M) / (m₂ : M),
        substructure_div_mem anStarExpLogFamily_inv_mem B aPos.property hm₂_mem⟩ < x' k := by
      have hdiv := embedding_map_div anStarExpLogFamily_inv_mem f aPos ⟨(m₂ : M), hm₂_mem⟩
      have hfm₂ : f ⟨(m₂ : M), hm₂_mem⟩ = (m₂ : N) := embedding_map_natCast_anStar f₀ m₂
      rw [hdiv, hfm₂, div_lt_iff₀ hm₂_posN]
      have hlt : (n₂ : N) * x' k < (m₂ : N) * x' k :=
        mul_lt_mul_of_pos_right (by dsimp only [m₂]; norm_cast; omega) (hx'_pos k)
      linarith
    have hhiM : x k < (m₁ : M) * (aPos : M) := (hcut_gt k _).mpr hhiN
    have hloM : (aPos : M) / (m₂ : M) < x k := (hcut_lt k _).mpr hloN
    have hloM' : (aPos : M) ≤ (m₂ : M) * x k := by
      have h := (div_lt_iff₀ hm₂_posM).mp hloM
      linarith
    have hveqM : ValEquiv (x k) (aPos : M) := by
      refine ⟨⟨m₁, ?_⟩, ⟨m₂, ?_⟩⟩
      · rw [abs_of_pos (hx_pos k), abs_of_pos habs_pos]; exact hhiM.le
      · rw [abs_of_pos (hx_pos k), abs_of_pos habs_pos]; exact hloM'
    exact hx_notVal k ⟨aPos.val, aPos.property, habs_pos.ne', hveqM⟩
  let Sset : ℕ → ℕ → Set M := fun m r ↦
    (B₀ : Set M) ∪ {y | ∃ j, m - r ≤ j ∧ j ≤ m ∧ y = x j}
  let Dsub : ℕ → ℕ → L_anStar.Substructure M := fun m r ↦
    Substructure.closure L_anStar (Sset m r)
  have hDsub_zero : ∀ m,
      Dsub m 0 = Substructure.closure L_anStar ((B₀ : Set M) ∪ {x m}) := fun m ↦ by
    dsimp only [Dsub]
    congr 1; ext y
    change (y ∈ (B₀ : Set M) ∨ ∃ j, m - 0 ≤ j ∧ j ≤ m ∧ y = x j) ↔
      (y ∈ (B₀ : Set M) ∨ y = x m)
    constructor
    · rintro (h | ⟨j, h1, h2, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (congrArg x (le_antisymm h2 (by omega)))
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨m, by omega, le_rfl, rfl⟩
  have hDsub_succ : ∀ m r, r + 1 ≤ m →
      Dsub m (r + 1) =
        Substructure.closure L_anStar ((Dsub m r : Set M) ∪ {x (m - (r + 1))}) := fun m r hrm ↦ by
    apply le_antisymm
    · refine Substructure.closure_le.mpr ?_
      rintro y (hyB | ⟨j, h1, h2, rfl⟩)
      · exact Substructure.subset_closure (Or.inl (Substructure.subset_closure (Or.inl hyB)))
      · by_cases hj : j = m - (r + 1)
        · subst hj; exact Substructure.subset_closure (Or.inr rfl)
        · have hj' : m - r ≤ j := by omega
          exact Substructure.subset_closure
            (Or.inl (Substructure.subset_closure (Or.inr ⟨j, hj', h2, rfl⟩)))
    · refine Substructure.closure_le.mpr ?_
      rintro y (hyD | hyx)
      · refine Substructure.closure_mono ?_ hyD
        rintro z (hzB | ⟨j, h1, h2, rfl⟩)
        · exact Or.inl hzB
        · exact Or.inr ⟨j, by omega, h2, rfl⟩
      · obtain rfl : y = x (m - (r + 1)) := hyx
        exact Substructure.subset_closure (Or.inr ⟨m - (r + 1), le_rfl, by omega, rfl⟩)
  have hdown : ∀ (m r : ℕ), r ≤ m →
      ∃ h : Dsub m r ↪[L_anStar] N,
        (∀ a : B₀, h ⟨(a : M), Substructure.subset_closure (Or.inl a.property)⟩ = f₀ a) ∧
        (∀ j (h1 : m - r ≤ j) (h2 : j ≤ m),
          h ⟨x j, Substructure.subset_closure (Or.inr ⟨j, h1, h2, rfl⟩)⟩ = x' j) ∧
        (∀ y ∈ Dsub m r, y ≠ 0 →
          ∃ (c : B) (_ : (c : M) ≠ 0) (q : Fin (r + 1) → ℚ),
            ValAsymp y ((c : M) * ∏ t : Fin (r + 1),
              rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t))) := by
    intro m r
    induction r with
    | zero =>
      intro _
      have hlt₀ : ∀ a : B₀, (a : M) < x m ↔ f₀ a < x' m := fun a ↦ hcut_lt m ⟨a.val, a.property⟩
      have hgt₀ : ∀ a : B₀, x m < (a : M) ↔ x' m < f₀ a := fun a ↦ hcut_gt m ⟨a.val, a.property⟩
      obtain ⟨h₀, hh₀B, hh₀x⟩ := exists_embedding_adj_of_sameCut_anStar B₀ f₀ hlt₀ hgt₀
      have heq0 := hDsub_zero m
      let h : Dsub m 0 ↪[L_anStar] N :=
        { toFun := fun z ↦ h₀ ⟨z.val, heq0 ▸ z.property⟩
          inj' := fun z₁ z₂ hz ↦ Subtype.ext (congrArg
            (Subtype.val : ↥(Substructure.closure L_anStar ((B₀ : Set M) ∪ {x m})) → M)
            (h₀.injective hz))
          map_fun' := fun {n} fn z ↦ h₀.map_fun fn (fun i ↦ ⟨(z i).val, heq0 ▸ (z i).property⟩)
          map_rel' := fun {n} r z ↦ h₀.map_rel r (fun i ↦ ⟨(z i).val, heq0 ▸ (z i).property⟩) }
      refine ⟨h, fun a ↦ hh₀B a, fun j h1 h2 ↦ ?_, fun y hy hy0 ↦ ?_⟩
      · have hjm : j = m := by omega
        subst hjm
        exact hh₀x
      · have hy' : y ∈ Substructure.closure L_anStar ((B₀ : Set M) ∪ {x m}) := heq0 ▸ hy
        obtain ⟨c₀, hc₀B₀, hc₀0, q₀, hasymp⟩ :=
          valAsymp_of_not_hasValIn_adj B₀ (hx_pos m) (hx_notVal m) hy' hy0
        refine ⟨⟨c₀, hc₀B₀⟩, hc₀0, fun _ ↦ q₀, ?_⟩
        rw [Fin.prod_univ_one]
        simpa only [Fin.val_zero, Nat.sub_zero] using hasymp
    | succ r ih =>
      intro hrm
      obtain ⟨h, hhB, hhx, hasymp⟩ := ih (Nat.le_of_succ_le hrm)
      let k : ℕ := m - (r + 1)
      have hk_succ : k + 1 = m - r := by omega
      let z : M := x k
      let z' : N := x' k
      have hz_pos : 0 < z := hx_pos k
      have hz'_pos : 0 < z' := hx'_pos k
      have hz_notVal : ¬ HasValIn (Dsub m r : Set M) z := by
        rintro ⟨y, hyD, hy0, hveq⟩
        obtain ⟨c, hc0, q, hya⟩ := hasymp y hyD hy0
        let P : M := ∏ t : Fin (r + 1),
          rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t)
        have hP_pos : 0 < P := Finset.prod_pos fun t _ ↦
          rpowM_pos anStarFamily_root_mem (hx_pos (m - t.val)) (q t)
        have hveq_cP : ValEquiv z (|(c : M)| * P) := by
          have h1 := valEquiv_trans hveq (valAsymp_valEquiv hya)
          have h2 : ValEquiv ((c : M) * P) (|(c : M)| * P) :=
            valEquiv_mul (valEquiv_symm (valEquiv_abs_left (c : M))) (valEquiv_refl P)
          exact valEquiv_trans h1 h2
        have hbdd : IsBoundedVal (logM z - logM (|(c : M)| * P)) :=
          (valEquiv_iff_isBoundedVal_logM_sub hz_pos (mul_pos (abs_pos.mpr hc0) hP_pos)).mp hveq_cP
        have hlogP : logM P = ∑ t : Fin (r + 1), (q t : M) * logM (x (m - t.val)) := by
          dsimp only [P]
          rw [logM_fin_prod _ (fun t ↦ rpowM_pos anStarFamily_root_mem (hx_pos (m - t.val)) (q t))]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [rpowM_anStar_eq_expLog, logM_rpowM (hx_pos (m - t.val)) (q t)]
        have hlog_cP : logM (|(c : M)| * P) =
            logM |(c : M)| + ∑ t : Fin (r + 1), (q t : M) * logM (x (m - t.val)) := by
          rw [logM_mul (abs_pos.mpr hc0) hP_pos, hlogP]
        let ε : M := logM z - logM (|(c : M)| * P)
        have heq_comb : (∑ t : Fin (r + 1), (q t : M) * logM (x (m - t.val))) + ε =
            ((d k : M) - logM |(c : M)|) + signed (s k) (x (m - r)) := by
          have hrec := hx_rec_s k
          rw [hk_succ] at hrec
          dsimp only [ε, z]
          rw [hlog_cP, hrec]
          ring
        have he_mem : (d k : M) - logM |(c : M)| ∈ B :=
          substructure_sub_mem B (d k).property (substructure_logM_mem B
              (substructure_abs_mem B c.property))
        have hlt := tower_valLt_linearComb B x d s hx_pos hx_notVal hx_inf hx_rec_s hrm q hbdd
          he_mem (s k)
        rw [heq_comb] at hlt
        exact not_valLt_self _ hlt
      have hcut_D : ∀ y : Dsub m r, ((y : M) < z ↔ h y < z') ∧ (z < (y : M) ↔ z' < h y) := by
        intro y
        rcases le_or_gt (y : M) 0 with hy_np | hy_pos
        · have hhy_np : h y ≤ 0 := by
            rw [← embedding_map_zero h]
            exact (embedding_le_iff h y ⟨0, substructure_zero_mem _⟩).mpr hy_np
          constructor
          · exact ⟨fun _ ↦ hhy_np.trans_lt hz'_pos, fun _ ↦ hy_np.trans_lt hz_pos⟩
          · exact ⟨fun hlt ↦ absurd (hlt.trans_le hy_np) (not_lt.mpr hz_pos.le),
              fun hlt ↦ absurd (hlt.trans_le hhy_np) (not_lt.mpr hz'_pos.le)⟩
        · have hhy_pos : 0 < h y := by
            rw [← embedding_map_zero h]
            exact (embedding_lt_iff h ⟨0, substructure_zero_mem _⟩ y).mpr hy_pos
          obtain ⟨c, hc0, q, hya⟩ := hasymp (y : M) y.property hy_pos.ne'
          let P : M := ∏ t : Fin (r + 1),
            rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t)
          let P' : N := ∏ t : Fin (r + 1),
            rpowM anStarFamily anStarFamily_root_mem (x' (m - t.val)) (q t)
          have hP_pos : 0 < P := Finset.prod_pos fun t _ ↦
            rpowM_pos anStarFamily_root_mem (hx_pos (m - t.val)) (q t)
          have hP'_pos : 0 < P' := Finset.prod_pos fun t _ ↦
            rpowM_pos anStarFamily_root_mem (hx'_pos (m - t.val)) (q t)
          have hc_pos : 0 < (c : M) := by
            have hmul := valAsymp_same_sign (valAsymp_symm hya) hy_pos
            exact (mul_pos_iff_of_pos_right hP_pos).mp hmul
          have hfc_pos : 0 < f c := by
            rw [← embedding_map_zero f]
            exact (embedding_lt_iff f ⟨0, substructure_zero_mem B⟩ c).mpr hc_pos
          have hcD : (c : M) ∈ Dsub m r := Substructure.subset_closure (Or.inl c.property)
          have hP_factors : ∀ t : Fin (r + 1),
              rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t) ∈ Dsub m r := fun t ↦
            substructure_rpowM_mem anStarFamily_root_mem anStarFamily_inv_mem (Dsub m r)
              (Substructure.subset_closure (Or.inr ⟨m - t.val, by omega, Nat.sub_le m t.val, rfl⟩))
              (q t)
          have hPD : P ∈ Dsub m r := substructure_fin_prod_mem_anStar (Dsub m r) _ hP_factors
          have hcPD : (c : M) * P ∈ Dsub m r := substructure_mul_mem (Dsub m r) hcD hPD
          have hmap_cP : h ⟨(c : M) * P, hcPD⟩ = f c * P' := by
            rw [embedding_map_mul h ⟨(c : M), hcD⟩ ⟨P, hPD⟩]
            have hhc : h ⟨(c : M), hcD⟩ = f c := hhB ⟨(c : M), c.property⟩
            have hhP : h ⟨P, hPD⟩ = P' := by
              rw [embedding_map_fin_prod_anStar h (fun t ↦ ⟨_, hP_factors t⟩) hPD]
              refine Finset.prod_congr rfl fun t _ ↦ ?_
              have hxtD : x (m - t.val) ∈ Dsub m r :=
                Substructure.subset_closure (Or.inr ⟨m - t.val, by omega, Nat.sub_le m t.val, rfl⟩)
              rw [embedding_map_rpowM_anStar h ⟨x (m - t.val), hxtD⟩ (q t) (hP_factors t),
                hhx (m - t.val) (by omega) (Nat.sub_le m t.val)]
            rw [hhc, hhP]
          have hyaN : ValAsymp (h y) (f c * P') := by
            rw [← hmap_cP]
            exact embedding_preserves_valAsymp_anStar h (b := ⟨(c : M) * P, hcPD⟩) hya
          let u : M := (y : M) / ((c : M) * P)
          let u' : N := h y / (f c * P')
          have hu_pos : 0 < u := div_pos hy_pos (mul_pos hc_pos hP_pos)
          have hu'_pos : 0 < u' := div_pos hhy_pos (mul_pos hfc_pos hP'_pos)
          have hlogu_bdd : IsBoundedVal (logM u) := by
            have hinf := (valAsymp_iff_isInfinitesimal_logM_sub hu_pos one_pos).mp
              (valAsymp_div_one hya)
            rw [logM_one, sub_zero] at hinf
            exact isBoundedVal_of_isInfinitesimal hinf
          have hlogu'_bdd : IsBoundedVal (logM u') := by
            have hinf := (valAsymp_iff_isInfinitesimal_logM_sub hu'_pos one_pos).mp
              (valAsymp_div_one hyaN)
            rw [logM_one, sub_zero] at hinf
            exact isBoundedVal_of_isInfinitesimal hinf
          have hlogP : logM P = ∑ t : Fin (r + 1), (q t : M) * logM (x (m - t.val)) := by
            dsimp only [P]
            rw [logM_fin_prod _ (fun t ↦ rpowM_pos anStarFamily_root_mem (hx_pos (m -
                t.val)) (q t))]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [rpowM_anStar_eq_expLog, logM_rpowM (hx_pos (m - t.val)) (q t)]
          have hlogP' : logM P' = ∑ t : Fin (r + 1), (q t : N) * logM (x' (m - t.val)) := by
            dsimp only [P']
            rw [logM_fin_prod_N _
              (fun t ↦ rpowM_pos anStarFamily_root_mem (hx'_pos (m - t.val)) (q t))]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [rpowM_anStar_eq_expLog, logM_rpowM (hx'_pos (m - t.val)) (q t)]
          have hlog_y : logM (y : M) = logM (c : M) + logM P + logM u := by
            rw [← logM_mul hc_pos hP_pos, ← logM_mul (mul_pos hc_pos hP_pos) hu_pos]
            dsimp only [u]
            rw [mul_div_cancel₀ (y : M) (mul_pos hc_pos hP_pos).ne']
          have hlog_hy : logM (h y) = logM (f c) + logM P' + logM u' := by
            rw [← logM_mul hfc_pos hP'_pos, ← logM_mul (mul_pos hfc_pos hP'_pos) hu'_pos]
            dsimp only [u']
            rw [mul_div_cancel₀ (h y) (mul_pos hfc_pos hP'_pos).ne']
          let eM : M := (d k : M) - logM (c : M)
          let eN : N := (d' k : N) - logM (f c)
          have heM_mem : eM ∈ B :=
              substructure_sub_mem B (d k).property (substructure_logM_mem B c.property)
          have heN_mem : eN ∈ B' :=
            substructure_sub_mem B' (d' k).property (substructure_logM_mem B' ⟨c, rfl⟩)
          have hfeM : f ⟨eM, heM_mem⟩ = eN := by
            rw [embedding_map_sub f (d k) ⟨logM (c : M), substructure_logM_mem B c.property⟩,
              embedding_map_logM f c]
          have hltM := tower_valLt_linearComb B x d s hx_pos hx_notVal hx_inf hx_rec_s hrm q
            hlogu_bdd heM_mem (s k)
          have hltN := tower_valLt_linearComb B' x' d' s hx'_pos hx'_notVal hx'_inf hx'_rec_s hrm q
            hlogu'_bdd heN_mem (s k)
          have hdiffM : logM (y : M) - logM z =
              ((∑ t : Fin (r + 1), (q t : M) * logM (x (m - t.val))) + logM u) -
                (eM + signed (s k) (x (m - r))) := by
            have hrec := hx_rec_s k
            rw [hk_succ] at hrec
            dsimp only [z, eM]
            rw [hlog_y, hlogP, hrec]
            ring
          have hdiffN : logM (h y) - logM z' =
              ((∑ t : Fin (r + 1), (q t : N) * logM (x' (m - t.val))) + logM u') -
                (eN + signed (s k) (x' (m - r))) := by
            have hrec := hx'_rec_s k
            rw [hk_succ] at hrec
            dsimp only [z', eN]
            rw [hlog_hy, hlogP', hrec]
            ring
          have hsgnM := valLt_sub_pos_iff hltM
          have hsgnN := valLt_sub_pos_iff hltN
          have hpos_iff : 0 < eM + signed (s k) (x (m - r)) ↔
              0 < eN + signed (s k) (x' (m - r)) := by
            cases hsk : s k
            · simp only [signed, Bool.false_eq_true, ↓reduceIte, sub_pos, ← sub_eq_add_neg]
              rw [← hfeM]
              exact hcut_gt (m - r) ⟨eM, heM_mem⟩
            · simp only [signed, ↓reduceIte]
              have h1 : 0 < eM + x (m - r) ↔ -eM < x (m - r) := by
                constructor <;> intro h <;> linarith
              have h2 : 0 < eN + x' (m - r) ↔ -eN < x' (m - r) := by
                constructor <;> intro h <;> linarith
              rw [h1, h2]
              have hfneg : f ⟨-eM, substructure_neg_mem B heM_mem⟩ = -eN := by
                rw [embedding_map_neg f ⟨eM, heM_mem⟩, hfeM]
              rw [← hfneg]
              exact hcut_lt (m - r) ⟨-eM, substructure_neg_mem B heM_mem⟩
          have hneg_iff : eM + signed (s k) (x (m - r)) < 0 ↔
              eN + signed (s k) (x' (m - r)) < 0 := by
            cases hsk : s k
            · simp only [signed, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg, sub_neg]
              rw [← hfeM]
              exact hcut_lt (m - r) ⟨eM, heM_mem⟩
            · simp only [signed, ↓reduceIte]
              have h1 : eM + x (m - r) < 0 ↔ x (m - r) < -eM := by
                constructor <;> intro h <;> linarith
              have h2 : eN + x' (m - r) < 0 ↔ x' (m - r) < -eN := by
                constructor <;> intro h <;> linarith
              rw [h1, h2]
              have hfneg : f ⟨-eM, substructure_neg_mem B heM_mem⟩ = -eN := by
                rw [embedding_map_neg f ⟨eM, heM_mem⟩, hfeM]
              rw [← hfneg]
              exact hcut_gt (m - r) ⟨-eM, substructure_neg_mem B heM_mem⟩
          constructor
          · rw [← logM_lt_logM hy_pos hz_pos, ← logM_lt_logM hhy_pos hz'_pos,
              ← sub_neg (a := logM (y : M)), ← sub_neg (a := logM (h y)),
              hdiffM, hdiffN, hsgnM.1, hsgnN.1, hpos_iff]
          · rw [← logM_lt_logM hz_pos hy_pos, ← logM_lt_logM hz'_pos hhy_pos,
              ← sub_pos (a := logM (y : M)), ← sub_pos (a := logM (h y)),
              hdiffM, hdiffN, hsgnM.2, hsgnN.2, hneg_iff]
      obtain ⟨h₁, hh₁D, hh₁z⟩ := exists_embedding_adj_of_sameCut_anStar (Dsub m r) h
        (fun y ↦ (hcut_D y).1) (fun y ↦ (hcut_D y).2)
      have heq_succ := hDsub_succ m r hrm
      let h' : Dsub m (r + 1) ↪[L_anStar] N :=
        { toFun := fun w ↦ h₁ ⟨w.val, heq_succ ▸ w.property⟩
          inj' := fun w₁ w₂ hw ↦ Subtype.ext (congrArg
            (Subtype.val : ↥(Substructure.closure L_anStar ((Dsub m r : Set M) ∪ {z})) → M)
            (h₁.injective hw))
          map_fun' := fun {n} fn w ↦ h₁.map_fun fn (fun i ↦ ⟨(w i).val, heq_succ ▸ (w i).property⟩)
          map_rel' := fun {n} rel w ↦ h₁.map_rel rel (fun i ↦ ⟨(w i).val, heq_succ ▸
              (w i).property⟩) }
      refine ⟨h', fun a ↦ ?_, fun j h1 h2 ↦ ?_, fun y hy hy0 ↦ ?_⟩
      · have hmem : (a : M) ∈ Dsub m r := Substructure.subset_closure (Or.inl a.property)
        have h1' := hh₁D ⟨(a : M), hmem⟩
        exact h1'.trans (hhB a)
      · by_cases hj : j = k
        · subst hj
          exact hh₁z
        · have hj' : m - r ≤ j := by omega
          have hmem : x j ∈ Dsub m r := Substructure.subset_closure (Or.inr ⟨j, hj', h2, rfl⟩)
          have h1' := hh₁D ⟨x j, hmem⟩
          exact h1'.trans (hhx j hj' h2)
      · have hy' : y ∈ Substructure.closure L_anStar ((Dsub m r : Set M) ∪ {z}) := heq_succ ▸ hy
        obtain ⟨c₀, hc₀D, hc₀0, q₀, hya⟩ := valAsymp_of_not_hasValIn_adj (Dsub m r) hz_pos
          hz_notVal hy' hy0
        obtain ⟨c₁, hc₁0, q₁, hc₀a⟩ := hasymp c₀ hc₀D hc₀0
        refine ⟨c₁, hc₁0, Fin.snoc (α := fun _ ↦ ℚ) q₁ q₀, ?_⟩
        have hprod : ∏ t : Fin (r + 2),
            rpowM anStarFamily anStarFamily_root_mem (x (m - t.val))
              (Fin.snoc (α := fun _ ↦ ℚ) q₁ q₀ t) =
            (∏ t : Fin (r + 1), rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q₁ t)) *
              rpowM anStarFamily anStarFamily_root_mem z q₀ := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun t _ ↦ ?_
            simp only [Fin.val_castSucc, Fin.snoc_castSucc]
          · simp only [Fin.val_last, Fin.snoc_last, z, k]
        rw [hprod, ← mul_assoc]
        exact valAsymp_trans hya (valAsymp_mul hc₀a (valAsymp_refl
          (rpowM_pos anStarFamily_root_mem hz_pos q₀).ne'))
  -- Assemble coherent chain `C_m := Dsub m m` and union `C := ⋃ m, C_m`.
  let C_m : ℕ → L_anStar.Substructure M := fun m ↦ Dsub m m
  let h_m : ∀ m, C_m m ↪[L_anStar] N := fun m ↦ (hdown m m le_rfl).choose
  have hh_mB : ∀ m (a : B₀),
      h_m m ⟨(a : M), Substructure.subset_closure (Or.inl a.property)⟩ = f₀ a :=
    fun m ↦ (hdown m m le_rfl).choose_spec.1
  have hh_mx : ∀ m j (hj : j ≤ m),
      h_m m ⟨x j, Substructure.subset_closure (Or.inr ⟨j, by omega, hj, rfl⟩)⟩ = x' j :=
    fun m j hj ↦ (hdown m m le_rfl).choose_spec.2.1 j (by omega) hj
  have hC_asymp : ∀ m y, y ∈ C_m m → y ≠ 0 →
      ∃ (c : B) (_ : (c : M) ≠ 0) (q : Fin (m + 1) → ℚ),
        ValAsymp y ((c : M) * ∏ t : Fin (m + 1),
          rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t)) :=
    fun m ↦ (hdown m m le_rfl).choose_spec.2.2
  have hC_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → C_m m₁ ≤ C_m m₂ := by
    intro m₁ m₂ hle
    refine Substructure.closure_mono ?_
    rintro y (hyB | ⟨j, _, hj, rfl⟩)
    · exact Or.inl hyB
    · exact Or.inr ⟨j, by omega, hj.trans hle, rfl⟩
  have hC_agree : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (y : C_m m₁),
      h_m m₂ ⟨(y : M), hC_mono hle y.property⟩ = h_m m₁ y := by
    intro m₁ m₂ hle ⟨y, hy⟩
    have hres : ∃ hz : y ∈ C_m m₁, h_m m₂ ⟨y, hC_mono hle hz⟩ = h_m m₁ ⟨y, hz⟩ := by
      refine Substructure.closure_induction (p := fun z ↦ ∃ hz : z ∈ C_m m₁,
        h_m m₂ ⟨z, hC_mono hle hz⟩ = h_m m₁ ⟨z, hz⟩) hy ?_ ?_
      · rintro z (hzB | ⟨j, h1, h2, rfl⟩)
        · exact ⟨Substructure.subset_closure (Or.inl hzB),
            (hh_mB m₂ ⟨z, hzB⟩).trans (hh_mB m₁ ⟨z, hzB⟩).symm⟩
        · exact ⟨Substructure.subset_closure (Or.inr ⟨j, h1, h2, rfl⟩),
            (hh_mx m₂ j (h2.trans hle)).trans (hh_mx m₁ j h2).symm⟩
      · intro n fn z ih
        have hzm : ∀ i, z i ∈ C_m m₁ := fun i ↦ (ih i).1
        refine ⟨(C_m m₁).fun_mem fn z hzm, ?_⟩
        have h2 := (h_m m₂).map_fun fn (fun i ↦ ⟨z i, hC_mono hle (hzm i)⟩)
        have h1 := (h_m m₁).map_fun fn (fun i ↦ ⟨z i, hzm i⟩)
        have harg2 : (funMap (L := L_anStar) fn (fun i ↦ (⟨z i, hC_mono hle (hzm i)⟩ : C_m m₂)) :
            C_m m₂) = ⟨funMap (L := L_anStar) fn z,
              (C_m m₂).fun_mem fn z (fun i ↦ hC_mono hle (hzm i))⟩ := rfl
        have harg1 : (funMap (L := L_anStar) fn (fun i ↦ (⟨z i, hzm i⟩ : C_m m₁)) : C_m m₁) =
            ⟨funMap (L := L_anStar) fn z, (C_m m₁).fun_mem fn z hzm⟩ := rfl
        rw [harg2] at h2
        rw [harg1] at h1
        rw [h2, h1]
        exact congrArg (funMap (L := L_anStar) fn) (funext fun i ↦ (ih i).2)
    exact hres.2
  have hfin_comm : ∀ {n : ℕ} (v : Fin n → M), (∀ i, ∃ m, v i ∈ C_m m) →
      ∃ m, ∀ i, v i ∈ C_m m := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro v hv
      obtain ⟨m₁, hm₁⟩ := ih (fun i : Fin k ↦ v i.castSucc) (fun i ↦ hv i.castSucc)
      obtain ⟨m₂, hm₂⟩ := hv (Fin.last k)
      refine ⟨max m₁ m₂, fun i ↦ Fin.lastCases (hC_mono (le_max_right m₁ m₂) hm₂)
        (fun j ↦ hC_mono (le_max_left m₁ m₂) (hm₁ j)) i⟩
  let C : L_anStar.Substructure M :=
    { carrier := {y | ∃ m, y ∈ C_m m}
      fun_mem := fun {n} fn v hv ↦ by
        obtain ⟨m, hm⟩ := hfin_comm v hv
        exact ⟨m, (C_m m).fun_mem fn v hm⟩ }
  let hCfun : C → N := fun y ↦ h_m y.property.choose ⟨y.val, y.property.choose_spec⟩
  have hhC_eq : ∀ (m : ℕ) (y : M) (hy : y ∈ C_m m), hCfun ⟨y, ⟨m, hy⟩⟩ = h_m m ⟨y, hy⟩ := by
    intro m y hy
    dsimp only [hCfun]
    let m' : ℕ := (⟨m, hy⟩ : y ∈ C).choose
    have hym' : y ∈ C_m m' := (⟨m, hy⟩ : y ∈ C).choose_spec
    rcases le_total m m' with hle | hle
    · exact hC_agree hle ⟨y, hy⟩
    · exact (hC_agree hle ⟨y, hym'⟩).symm
  let hC : C ↪[L_anStar] N :=
    { toFun := hCfun
      inj' := fun y₁ y₂ h12 ↦ by
        obtain ⟨m, hm⟩ := hfin_comm ![y₁.val, y₂.val]
          (fun i ↦ by fin_cases i <;> [exact y₁.property; exact y₂.property])
        have h1 : hCfun y₁ = h_m m ⟨y₁.val, hm 0⟩ := hhC_eq m y₁.val (hm 0)
        have h2 : hCfun y₂ = h_m m ⟨y₂.val, hm 1⟩ := hhC_eq m y₂.val (hm 1)
        rw [h1, h2] at h12
        exact Subtype.ext (congrArg (Subtype.val : C_m m → M) ((h_m m).injective h12))
      map_fun' := fun {n} fn v ↦ by
        obtain ⟨m, hm⟩ := hfin_comm (fun i ↦ (v i).val) (fun i ↦ (v i).property)
        have hfv : funMap (L := L_anStar) fn (fun i ↦ (v i).val) ∈ C_m m :=
          (C_m m).fun_mem fn (fun i ↦ (v i).val) hm
        have hlhs : hCfun (funMap (L := L_anStar) fn v) = h_m m ⟨_, hfv⟩ :=
          hhC_eq m _ hfv
        have hmmap := (h_m m).map_fun fn (fun i ↦ ⟨(v i).val, hm i⟩)
        have harg : (funMap (L := L_anStar) fn (fun i ↦ (⟨(v i).val, hm i⟩ : C_m m)) : C_m m) =
            ⟨funMap (L := L_anStar) fn (fun i ↦ (v i).val), hfv⟩ := rfl
        rw [harg] at hmmap
        rw [hlhs, hmmap]
        refine congrArg (funMap (L := L_anStar) fn) ?_
        ext i; exact (hhC_eq m (v i).val (hm i)).symm
      map_rel' := fun {n} rel v ↦ by
        obtain ⟨m, hm⟩ := hfin_comm (fun i ↦ (v i).val) (fun i ↦ (v i).property)
        have hmmap := (h_m m).map_rel rel (fun i ↦ ⟨(v i).val, hm i⟩)
        have harg : (hCfun ∘ v) = (⇑(h_m m) ∘ fun i ↦ ⟨(v i).val, hm i⟩) := by
          ext i; exact hhC_eq m (v i).val (hm i)
        rw [harg]; exact hmmap }
  have hBC : (B : Set M) ⊆ (C : Set M) :=
    fun a ha ↦ ⟨0, Substructure.subset_closure (Or.inl ha)⟩
  have hxC : ∀ j, x j ∈ C :=
    fun j ↦ ⟨j, Substructure.subset_closure (Or.inr ⟨j, by omega, le_rfl, rfl⟩)⟩
  have hhCB : ∀ a : B, hC ⟨(a : M), hBC a.property⟩ = f a := fun a ↦
    (hhC_eq 0 (a : M) (Substructure.subset_closure (Or.inl a.property))).trans
        (hh_mB 0 ⟨(a : M), a.property⟩)
  have hhCx : ∀ j, hC ⟨x j, hxC j⟩ = x' j := fun j ↦
    (hhC_eq j (x j) (Substructure.subset_closure (Or.inr ⟨j, by omega, le_rfl, rfl⟩))).trans
      (hh_mx j j le_rfl)
  -- `logM`-closure of `C` and preservation of `logM` by `hC`.
  have hlog_xC : ∀ j, logM (x j) ∈ C := fun j ↦ by
    rw [hx_rec_s j]
    refine substructure_add_mem C (hBC (d j).property) ?_
    cases s j
    · exact substructure_neg_mem C (hxC (j + 1))
    · exact hxC (j + 1)
  have hhC_log_x : ∀ j, hC ⟨logM (x j), hlog_xC j⟩ = logM (x' j) := fun j ↦ by
    rw [hx'_rec_s j]
    have hsgn_mem : signed (s j) (x (j + 1)) ∈ C := by
      cases s j
      · exact substructure_neg_mem C (hxC (j + 1))
      · exact hxC (j + 1)
    have hsub : (⟨logM (x j), hlog_xC j⟩ : C) =
        ⟨(d j : M) + signed (s j) (x (j + 1)),
          substructure_add_mem C (hBC (d j).property) hsgn_mem⟩ := Subtype.ext (hx_rec_s j)
    rw [hsub, embedding_map_add hC ⟨(d j : M), hBC (d j).property⟩ ⟨signed (s j) (x (j +
        1)), hsgn_mem⟩]
    rw [hhCB (d j)]
    change f (d j) + hC ⟨signed (s j) (x (j + 1)), hsgn_mem⟩ =
      f (d j) + signed (s j) (x' (j + 1))
    congr 1
    by_cases hsk : s j = true
    · have hsub2 : (⟨signed (s j) (x (j + 1)), hsgn_mem⟩ : C) =
          ⟨x (j + 1), hxC (j + 1)⟩ :=
        Subtype.ext (by simp [signed, hsk])
      rw [hsub2, hhCx (j + 1)]
      simp [signed, hsk]
    · have hsub2 : (⟨signed (s j) (x (j + 1)), hsgn_mem⟩ : C) =
          ⟨-(x (j + 1)), substructure_neg_mem C (hxC (j + 1))⟩ :=
        Subtype.ext (by simp [signed, hsk])
      rw [hsub2, embedding_map_neg hC ⟨x (j + 1), hxC (j + 1)⟩, hhCx (j + 1)]
      simp [signed, hsk]
  have hClog : ∀ y ∈ C, logM y ∈ C := by
    rintro y ⟨m, hym⟩
    rcases le_or_gt y 0 with hy_np | hy_pos
    · rw [logM_of_nonpos hy_np]; exact substructure_zero_mem C
    · obtain ⟨c, hc0, q, hya⟩ := hC_asymp m y hym hy_pos.ne'
      let P : M := ∏ t : Fin (m + 1),
        rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t)
      have hP_pos : 0 < P := Finset.prod_pos fun t _ ↦
        rpowM_pos anStarFamily_root_mem (hx_pos (m - t.val)) (q t)
      have hc_pos : 0 < (c : M) :=
        (mul_pos_iff_of_pos_right hP_pos).mp (valAsymp_same_sign (valAsymp_symm hya) hy_pos)
      have hPC : P ∈ C := substructure_fin_prod_mem_anStar C _ fun t ↦
        substructure_rpowM_mem anStarFamily_root_mem anStarFamily_inv_mem C (hxC (m - t.val)) (q t)
      let u : M := y / ((c : M) * P)
      have hu_pos : 0 < u := div_pos hy_pos (mul_pos hc_pos hP_pos)
      have huC : u ∈ C := substructure_div_mem anStarFamily_inv_mem C ⟨m, hym⟩
        (substructure_mul_mem C (hBC c.property) hPC)
      have hloguC : logM u ∈ C :=
        substructure_logM_mem_of_valAsymp_one C huC (valAsymp_div_one hya)
      have hlogP : logM P = ∑ t : Fin (m + 1), (q t : M) * logM (x (m - t.val)) := by
        dsimp only [P]
        rw [logM_fin_prod _ (fun t ↦ rpowM_pos anStarFamily_root_mem (hx_pos (m - t.val)) (q t))]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [rpowM_anStar_eq_expLog, logM_rpowM (hx_pos (m - t.val)) (q t)]
      have hlogPC : logM P ∈ C := by
        rw [hlogP]
        exact substructure_fin_sum_mem_anStar C _ fun t ↦
          substructure_mul_mem C (substructure_ratCast_mem C (q t)) (hlog_xC (m - t.val))
      have hdecomp : logM y = logM (c : M) + logM P + logM u := by
        rw [← logM_mul hc_pos hP_pos, ← logM_mul (mul_pos hc_pos hP_pos) hu_pos]
        dsimp only [u]
        rw [mul_div_cancel₀ y (mul_pos hc_pos hP_pos).ne']
      rw [hdecomp]
      exact substructure_add_mem C
        (substructure_add_mem C (hBC (substructure_logM_mem B c.property)) hlogPC) hloguC
  have hhClog : ∀ (y : C) (hy : logM (y : M) ∈ C), hC ⟨logM (y : M), hy⟩ = logM (hC y) := by
    rintro ⟨y, ⟨m, hym⟩⟩ hy
    rcases le_or_gt y 0 with hy_np | hy_pos
    · have hhy_np : hC ⟨y, ⟨m, hym⟩⟩ ≤ 0 := by
        rw [← embedding_map_zero hC]
        exact (embedding_le_iff hC ⟨y, ⟨m, hym⟩⟩ ⟨0, substructure_zero_mem C⟩).mpr hy_np
      rw [logM_of_nonpos hhy_np]
      have hsub : (⟨logM y, hy⟩ : C) = ⟨0, substructure_zero_mem C⟩ :=
        Subtype.ext (logM_of_nonpos hy_np)
      rw [hsub, embedding_map_zero hC]
    · obtain ⟨c, hc0, q, hya⟩ := hC_asymp m y hym hy_pos.ne'
      let P : M := ∏ t : Fin (m + 1),
        rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t)
      let P' : N := ∏ t : Fin (m + 1),
        rpowM anStarFamily anStarFamily_root_mem (x' (m - t.val)) (q t)
      have hP_pos : 0 < P := Finset.prod_pos fun t _ ↦
        rpowM_pos anStarFamily_root_mem (hx_pos (m - t.val)) (q t)
      have hP'_pos : 0 < P' := Finset.prod_pos fun t _ ↦
        rpowM_pos anStarFamily_root_mem (hx'_pos (m - t.val)) (q t)
      have hc_pos : 0 < (c : M) :=
        (mul_pos_iff_of_pos_right hP_pos).mp (valAsymp_same_sign (valAsymp_symm hya) hy_pos)
      have hfc_pos : 0 < f c := by
        rw [← embedding_map_zero f]
        exact (embedding_lt_iff f ⟨0, substructure_zero_mem B⟩ c).mpr hc_pos
      have hP_fac : ∀ t : Fin (m + 1),
          rpowM anStarFamily anStarFamily_root_mem (x (m - t.val)) (q t) ∈ C := fun t ↦
        substructure_rpowM_mem anStarFamily_root_mem anStarFamily_inv_mem C (hxC (m - t.val)) (q t)
      have hPC : P ∈ C := substructure_fin_prod_mem_anStar C _ hP_fac
      have hcPC : (c : M) * P ∈ C := substructure_mul_mem C (hBC c.property) hPC
      let u : M := y / ((c : M) * P)
      have hu_pos : 0 < u := div_pos hy_pos (mul_pos hc_pos hP_pos)
      have huC : u ∈ C := substructure_div_mem anStarFamily_inv_mem C ⟨m, hym⟩ hcPC
      have hloguC : logM u ∈ C :=
        substructure_logM_mem_of_valAsymp_one C huC (valAsymp_div_one hya)
      have hlogP : logM P = ∑ t : Fin (m + 1), (q t : M) * logM (x (m - t.val)) := by
        dsimp only [P]
        rw [logM_fin_prod _ (fun t ↦ rpowM_pos anStarFamily_root_mem (hx_pos (m - t.val)) (q t))]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [rpowM_anStar_eq_expLog, logM_rpowM (hx_pos (m - t.val)) (q t)]
      have hlogP' : logM P' = ∑ t : Fin (m + 1), (q t : N) * logM (x' (m - t.val)) := by
        dsimp only [P']
        rw [logM_fin_prod_N _ (fun t ↦ rpowM_pos anStarFamily_root_mem (hx'_pos (m - t.val)) (q t))]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [rpowM_anStar_eq_expLog, logM_rpowM (hx'_pos (m - t.val)) (q t)]
      have htermC : ∀ t : Fin (m + 1), (q t : M) * logM (x (m - t.val)) ∈ C := fun t ↦
        substructure_mul_mem C (substructure_ratCast_mem C (q t)) (hlog_xC (m - t.val))
      have hlogPC : logM P ∈ C := by
        rw [hlogP]; exact substructure_fin_sum_mem_anStar C _ htermC
      have hlogcC : logM (c : M) ∈ C := hBC (substructure_logM_mem B c.property)
      have hdecomp : logM y = logM (c : M) + logM P + logM u := by
        rw [← logM_mul hc_pos hP_pos, ← logM_mul (mul_pos hc_pos hP_pos) hu_pos]
        dsimp only [u]
        rw [mul_div_cancel₀ y (mul_pos hc_pos hP_pos).ne']
      have hsub : (⟨logM y, hy⟩ : C) =
          ⟨logM (c : M) + logM P + logM u,
            substructure_add_mem C (substructure_add_mem C hlogcC hlogPC) hloguC⟩ :=
        Subtype.ext hdecomp
      rw [hsub, embedding_map_add hC ⟨_, substructure_add_mem C hlogcC hlogPC⟩ ⟨logM u, hloguC⟩,
        embedding_map_add hC ⟨logM (c : M), hlogcC⟩ ⟨logM P, hlogPC⟩]
      have h1 : hC ⟨logM (c : M), hlogcC⟩ = logM (f c) :=
        (hhCB ⟨logM (c : M), substructure_logM_mem B c.property⟩).trans (embedding_map_logM f c)
      have h2 : hC ⟨logM P, hlogPC⟩ = logM P' := by
        have hsubP : (⟨logM P, hlogPC⟩ : C) =
            ⟨∑ t : Fin (m + 1), (q t : M) * logM (x (m - t.val)),
              substructure_fin_sum_mem_anStar C _ htermC⟩ := Subtype.ext hlogP
        rw [hsubP, embedding_map_fin_sum_anStar hC (fun t ↦ ⟨_, htermC t⟩) _, hlogP']
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [embedding_map_mul hC ⟨(q t : M), substructure_ratCast_mem C (q t)⟩
            ⟨logM (x (m - t.val)), hlog_xC (m - t.val)⟩,
          embedding_map_ratCast_anStar hC (q t) _, hhC_log_x (m - t.val)]
      have h3 : hC ⟨logM u, hloguC⟩ = logM (hC ⟨u, huC⟩) :=
        embedding_map_logM_of_valAsymp_one hC (u := ⟨u, huC⟩) (valAsymp_div_one hya) hloguC
      rw [h1, h2, h3]
      have hfu_pos : 0 < hC ⟨u, huC⟩ := by
        rw [← embedding_map_zero hC]
        exact (embedding_lt_iff hC ⟨0, substructure_zero_mem C⟩ ⟨u, huC⟩).mpr hu_pos
      rw [← logM_mul hfc_pos hP'_pos, ← logM_mul (mul_pos hfc_pos hP'_pos) hfu_pos]
      have hhP : hC ⟨P, hPC⟩ = P' := by
        rw [embedding_map_fin_prod_anStar hC (fun t ↦ ⟨_, hP_fac t⟩) hPC]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [embedding_map_rpowM_anStar hC ⟨x (m - t.val), hxC (m - t.val)⟩ (q t) (hP_fac t),
          hhCx (m - t.val)]
      have hhcP : hC ⟨(c : M) * P, hcPC⟩ = f c * P' := by
        rw [embedding_map_mul hC ⟨(c : M), hBC c.property⟩ ⟨P, hPC⟩, hhCB c, hhP]
      rw [← hhcP, ← embedding_map_mul hC ⟨(c : M) * P, hcPC⟩ ⟨u, huC⟩]
      exact congrArg (fun z ↦ logM (hC z))
        (Subtype.ext (mul_div_cancel₀ y (mul_pos hc_pos hP_pos).ne'))
  obtain ⟨E, g, hCE, hgC⟩ := exists_expClosed_embedding_extension C hC hClog hhClog
  have hBE : B ≤ E := hBC.trans hCE
  have hx0E : x 0 ∈ E := hCE (hxC 0)
  refine ⟨E, g, hBE, hx0E, fun a ↦ (hgC ⟨(a : M), hBC a.property⟩).trans (hhCB a),
    (hgC ⟨x 0, hxC 0⟩).trans (hhCx 0)⟩

end ImmediateAndTower

end Real
