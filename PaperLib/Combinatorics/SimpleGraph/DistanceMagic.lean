module

public import PaperLib.Combinatorics.SimpleGraph.AdditiveColoring
public import PaperLib.Combinatorics.SimpleGraph.WheelCriticalGroup

/-!
# Distance Magic Labelings of Simple Graphs

Reusable theory of distance magic vertex labelings and distance magic simple graphs on
canonical Mathlib `SimpleGraph` carriers (and `SimpleGraph.wheelGraph`), reusing
`SimpleGraph.neighborSum` from `PaperLib.Combinatorics.SimpleGraph.AdditiveColoring` and
wheel-graph neighborhoods from `PaperLib.Combinatorics.SimpleGraph.WheelCriticalGroup`.

## Main declarations

- **Distance magic labelings**: `SimpleGraph.IsDistanceMagicLabeling`,
  `SimpleGraph.isDistanceMagicLabeling_def`, `SimpleGraph.isDistanceMagicLabeling_iff`,
  `SimpleGraph.IsDistanceMagicLabeling.bijOn`, `SimpleGraph.IsDistanceMagicLabeling.one_le`,
  `SimpleGraph.IsDistanceMagicLabeling.pos`, `SimpleGraph.IsDistanceMagicLabeling.le_card`,
  `SimpleGraph.IsDistanceMagicLabeling.injective`, `SimpleGraph.IsDistanceMagicLabeling.surjOn`,
  `SimpleGraph.IsDistanceMagicLabeling.exists_eq_of_mem_Icc`,
  `SimpleGraph.IsDistanceMagicLabeling.exists_magic_constant`,
  `SimpleGraph.IsDistanceMagicLabeling.two_mul_sum_eq`,
  `SimpleGraph.isDistanceMagicLabeling_congr_decidable`,
  `SimpleGraph.Iso.isDistanceMagicLabeling_iff`.
- **Distance magic graphs**: `SimpleGraph.IsDistanceMagic`, `SimpleGraph.isDistanceMagic_def`,
  `SimpleGraph.isDistanceMagic_iff`, `SimpleGraph.IsDistanceMagicLabeling.isDistanceMagic`,
  `SimpleGraph.isDistanceMagic_of_isEmpty`, `SimpleGraph.isDistanceMagic_of_subsingleton`,
  `SimpleGraph.Iso.isDistanceMagic_iff`.
- **Weight-sum & degree identity**: `SimpleGraph.sum_neighborSum_nsmul`,
  `SimpleGraph.sum_neighborSum`, `SimpleGraph.sum_neighborSum_eq_of_forall`,
  `SimpleGraph.IsDistanceMagicLabeling.exists_sum_neighborSum_eq`.
- **Structural obstructions**: `SimpleGraph.not_isDistanceMagic_of_card_symmDiff_mem`,
  `SimpleGraph.not_isDistanceMagic_of_card_symmDiff_eq_one`,
  `SimpleGraph.not_isDistanceMagic_of_card_symmDiff_eq_two`,
  `SimpleGraph.IsRegularOfDegree.not_isDistanceMagic_of_odd`.
- **Cycle and wheel characterizations**: `SimpleGraph.cycleGraph_four_isDistanceMagicLabeling`,
  `SimpleGraph.cycleGraph_isDistanceMagic_iff`,
  `SimpleGraph.wheelGraph_four_isDistanceMagicLabeling`,
  `SimpleGraph.wheelGraph_isDistanceMagic_iff`.
- **Concrete witnesses**: `SimpleGraph.pathGraph_three_isDistanceMagicLabeling`,
  `SimpleGraph.isDistanceMagic_pathGraph_three`, `SimpleGraph.bot_fin_one_isDistanceMagicLabeling`,
  `SimpleGraph.isDistanceMagic_fin_one`, `SimpleGraph.not_isDistanceMagic_top_fin_two`,
  `SimpleGraph.isDistanceMagic_cycleGraph_four`, `SimpleGraph.not_isDistanceMagic_cycleGraph_five`,
  `SimpleGraph.isDistanceMagic_wheelGraph_four`, `SimpleGraph.not_isDistanceMagic_wheelGraph_three`.

## References

* Ravindra Pawar, Tarkehswar Singh, *Distance Magic Labeling of Generalised Mycielskian Graphs*,
  arXiv:2306.07578 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Distance Magic Labelings and Distance Magic Graphs -/

section DistanceMagicDefs

variable {V W : Type*}

/-- A vertex labeling `f : V → ℕ` is a **distance magic labeling** of a finite simple graph `G`
if `f` bijects `V` onto `{1, ..., |V|}` and every vertex has the same open-neighborhood sum
`G.neighborSum f v`. -/
def IsDistanceMagicLabeling (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : V → ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧ ∃ k : ℕ, ∀ v : V, G.neighborSum f v = k

lemma isDistanceMagicLabeling_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : V → ℕ) :
    G.IsDistanceMagicLabeling f =
      (Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
        ∃ k : ℕ, ∀ v : V, G.neighborSum f v = k) := rfl

@[simp, grind =]
lemma isDistanceMagicLabeling_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} :
    G.IsDistanceMagicLabeling f ↔
      Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
        ∃ k : ℕ, ∀ v : V, G.neighborSum f v = k := Iff.rfl

lemma IsDistanceMagicLabeling.bijOn {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := hf.1

lemma IsDistanceMagicLabeling.one_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) (v : V) : 1 ≤ f v :=
  (hf.1.mapsTo (Set.mem_univ v)).1

lemma IsDistanceMagicLabeling.pos {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) (v : V) : 0 < f v :=
  hf.one_le v

lemma IsDistanceMagicLabeling.le_card {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) (v : V) : f v ≤ Fintype.card V :=
  (hf.1.mapsTo (Set.mem_univ v)).2

lemma IsDistanceMagicLabeling.injective {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) : Function.Injective f :=
  Set.injOn_univ.mp hf.1.injOn

lemma IsDistanceMagicLabeling.surjOn {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) :
    Set.SurjOn f Set.univ (Set.Icc 1 (Fintype.card V)) :=
  hf.1.surjOn

lemma IsDistanceMagicLabeling.exists_eq_of_mem_Icc {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) {c : ℕ}
    (hc : c ∈ Set.Icc 1 (Fintype.card V)) : ∃ v : V, f v = c := by
  obtain ⟨v, _, hv⟩ := hf.surjOn hc
  exact ⟨v, hv⟩

lemma IsDistanceMagicLabeling.exists_magic_constant {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) :
    ∃ k : ℕ, ∀ v : V, G.neighborSum f v = k := hf.2

private lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), mul_add, ih]
    ring

/-- Twice the sum of all vertex labels in a distance magic labeling equals `|V| * (|V| + 1)`. -/
theorem IsDistanceMagicLabeling.two_mul_sum_eq {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) :
    2 * ∑ v : V, f v = Fintype.card V * (Fintype.card V + 1) := by
  have hsum : ∑ v : V, f v = ∑ i ∈ Finset.Icc 1 (Fintype.card V), i := by
    refine Finset.sum_bij (fun v _ ↦ f v)
      (fun v _ ↦ Finset.mem_Icc.mpr ⟨hf.one_le v, hf.le_card v⟩)
      (fun _ _ _ _ h ↦ hf.injective h)
      (fun c hc ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨v, hv⟩ := hf.exists_eq_of_mem_Icc (Finset.mem_Icc.mp hc)
    exact ⟨v, Finset.mem_univ v, hv⟩
  rw [hsum, two_mul_sum_Icc_one]

/-- `SimpleGraph.IsDistanceMagicLabeling` is independent of the `DecidableRel G.Adj` instance. -/
theorem isDistanceMagicLabeling_congr_decidable (G : SimpleGraph V) [Fintype V] (f : V → ℕ)
    (d₁ d₂ : DecidableRel G.Adj) :
    @IsDistanceMagicLabeling V G _ d₁ f ↔ @IsDistanceMagicLabeling V G _ d₂ f := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma isDistanceMagicLabeling_congr_inst (G : SimpleGraph V) (f : V → ℕ)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @IsDistanceMagicLabeling V G f₁ d₁ f ↔ @IsDistanceMagicLabeling V G f₂ d₂ f := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDistanceMagicLabeling`. -/
theorem Iso.isDistanceMagicLabeling_iff {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V]
    [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (f : W → ℕ) :
    G.IsDistanceMagicLabeling (f ∘ e) ↔ H.IsDistanceMagicLabeling f := by
  rw [SimpleGraph.isDistanceMagicLabeling_iff, SimpleGraph.isDistanceMagicLabeling_iff,
    Fintype.card_congr e.toEquiv]
  refine and_congr ?_ ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun w ↦ ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, fun v ↦ ?_⟩⟩
  · have hbij : Set.BijOn e Set.univ Set.univ := e.toEquiv.bijective.bijOn_univ
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp hbij⟩
    have h' := h.comp e.toEquiv.symm.bijective.bijOn_univ
    rwa [show (f ∘ e) ∘ e.toEquiv.symm = f from
      funext fun w ↦ congrArg f (e.apply_symm_apply w)] at h'
  · have h := hk (e.symm w)
    rwa [e.neighborSum_comp, e.apply_symm_apply] at h
  · rw [e.neighborSum_comp]; exact hk (e v)

/-- A finite simple graph `G` is **distance magic** if it admits a distance magic labeling
(independent of `Fintype` and `DecidableRel` instances). -/
def IsDistanceMagic (G : SimpleGraph V) [Finite V] : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ f : V → ℕ, G.IsDistanceMagicLabeling f

lemma isDistanceMagic_def (G : SimpleGraph V) [Finite V] :
    G.IsDistanceMagic = (let _ : Fintype V := Fintype.ofFinite V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ f : V → ℕ, G.IsDistanceMagicLabeling f) := rfl

/-- Characterization of `SimpleGraph.IsDistanceMagic` with respect to any `Fintype V` and
`DecidableRel G.Adj`. -/
theorem isDistanceMagic_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.IsDistanceMagic ↔ ∃ f : V → ℕ, G.IsDistanceMagicLabeling f := by
  rw [isDistanceMagic_def]
  exact exists_congr fun f ↦ isDistanceMagicLabeling_congr_inst G f _ _ _ _

/-- Any distance magic labeling of `G` witnesses that `G` is distance magic. -/
theorem IsDistanceMagicLabeling.isDistanceMagic {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) : G.IsDistanceMagic :=
  isDistanceMagic_iff.mpr ⟨f, hf⟩

/-- Every simple graph on an empty vertex type is vacuously distance magic. -/
theorem isDistanceMagic_of_isEmpty (G : SimpleGraph V) [Finite V] [IsEmpty V] :
    G.IsDistanceMagic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  refine isDistanceMagic_iff.mpr ⟨isEmptyElim, ⟨?_, 0, fun v ↦ isEmptyElim v⟩⟩
  rw [Fintype.card_eq_zero]
  exact ⟨fun v _ ↦ isEmptyElim v, fun u _ ↦ isEmptyElim u, fun x hx ↦ by simp at hx⟩

private lemma bijOn_Icc_of_injective {V : Type*} [Fintype V] {f : V → ℕ}
    (hbnd : ∀ v : V, 1 ≤ f v ∧ f v ≤ Fintype.card V) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  refine ⟨fun v _ ↦ hbnd v, hinj.injOn, fun c hc ↦ ?_⟩
  have himg : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (hbnd v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]
      omega
  have hmem : c ∈ Finset.univ.image f := himg ▸ Finset.mem_Icc.mpr hc
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, Set.mem_univ v, hv⟩

/-- Every simple graph on a subsingleton finite vertex type is distance magic. -/
theorem isDistanceMagic_of_subsingleton (G : SimpleGraph V) [Finite V] [Subsingleton V] :
    G.IsDistanceMagic := by
  by_cases hV : IsEmpty V
  · exact isDistanceMagic_of_isEmpty G
  · have hne : Nonempty V := not_isEmpty_iff.mp hV
    let _ : Fintype V := Fintype.ofFinite V
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    refine isDistanceMagic_iff.mpr ⟨fun _ ↦ 1,
      ⟨bijOn_Icc_of_injective (fun _ ↦ ⟨le_rfl, Fintype.card_pos⟩)
        (fun _ _ _ ↦ Subsingleton.elim _ _), 0, fun v ↦ ?_⟩⟩
    rw [neighborSum_def]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    exact absurd (Subsingleton.elim v w) (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw))

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDistanceMagic`. -/
theorem Iso.isDistanceMagic_iff {G : SimpleGraph V} {H : SimpleGraph W} [Finite V] [Finite W]
    (e : G ≃g H) : G.IsDistanceMagic ↔ H.IsDistanceMagic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [G.isDistanceMagic_iff, H.isDistanceMagic_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, (e.isDistanceMagicLabeling_iff (f ∘ e.symm)).mp ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, (e.isDistanceMagicLabeling_iff f).mpr hf⟩⟩
  convert hf using 1; ext v; simp

end DistanceMagicDefs

/-! ### 2. Weight-Sum and Degree Identity -/

section WeightSums

variable {V : Type*}

/-- General double-counting identity for neighborhood sums over an additive commutative monoid:
summing `G.neighborSum f v` over all `v : V` yields `∑ v : V, G.degree v • f v`. -/
theorem sum_neighborSum_nsmul (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {M : Type*}
    [AddCommMonoid M] (f : V → M) :
    ∑ v : V, G.neighborSum f v = ∑ v : V, G.degree v • f v := by
  classical
  have hrow : ∀ v : V, G.neighborSum f v = ∑ w : V, if G.Adj v w then f w else 0 := fun v ↦ by
    rw [neighborSum_def, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext w; simp [mem_neighborFinset]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfilt : (Finset.univ.filter fun v : V ↦ G.Adj v w) = G.neighborFinset w := by
    ext v; simp [mem_neighborFinset, G.adj_comm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
    G.card_neighborFinset_eq_degree]

/-- Double-counting identity for `ℕ`-valued neighborhood sums:
`∑ v : V, G.neighborSum f v = ∑ v : V, G.degree v * f v`. -/
theorem sum_neighborSum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (f : V → ℕ) :
    ∑ v : V, G.neighborSum f v = ∑ v : V, G.degree v * f v := by
  simpa [smul_eq_mul] using sum_neighborSum_nsmul G f

/-- Whenever all vertices of `G` share a constant neighborhood sum `k` under `f : V → ℕ`, the
sum of neighborhood sums equals `∑ v : V, G.degree v * f v`, which equals `k * Fintype.card V`. -/
theorem sum_neighborSum_eq_of_forall {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} {k : ℕ} (hk : ∀ v : V, G.neighborSum f v = k) :
    ∑ v : V, G.neighborSum f v = ∑ v : V, G.degree v * f v ∧
      ∑ v : V, G.degree v * f v = k * Fintype.card V := by
  have h1 : ∑ v : V, G.neighborSum f v = ∑ v : V, G.degree v * f v := sum_neighborSum G f
  refine ⟨h1, ?_⟩
  rw [← h1]
  simp_rw [hk]
  simp [Finset.sum_const, mul_comm]

/-- For any distance magic labeling `f` of `G`, there exists a magic constant `k : ℕ` satisfying
`∀ v : V, G.neighborSum f v = k` together with the weighted degree-sum identity
`∑ v : V, G.neighborSum f v = ∑ v : V, G.degree v * f v` and
`∑ v : V, G.degree v * f v = k * Fintype.card V`. -/
theorem IsDistanceMagicLabeling.exists_sum_neighborSum_eq {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsDistanceMagicLabeling f) :
    ∃ k : ℕ, (∀ v : V, G.neighborSum f v = k) ∧
      ∑ v : V, G.neighborSum f v = ∑ v : V, G.degree v * f v ∧
        ∑ v : V, G.degree v * f v = k * Fintype.card V := by
  obtain ⟨k, hk⟩ := hf.exists_magic_constant
  exact ⟨k, hk, sum_neighborSum_eq_of_forall hk⟩

end WeightSums

/-! ### 3. Symmetric-Difference and Odd-Regular Obstructions -/

section Obstructions

variable {V : Type*}

private lemma neighborSum_eq_iff_sdiff_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (f : V → ℕ) (x y : V) :
    G.neighborSum f x = G.neighborSum f y ↔
      ∑ w ∈ G.neighborFinset x \ G.neighborFinset y, f w =
        ∑ w ∈ G.neighborFinset y \ G.neighborFinset x, f w := by
  have hx : G.neighborSum f x =
      ∑ w ∈ G.neighborFinset x \ G.neighborFinset y, f w +
        ∑ w ∈ G.neighborFinset x ∩ G.neighborFinset y, f w := by
    rw [neighborSum_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hy : G.neighborSum f y =
      ∑ w ∈ G.neighborFinset y \ G.neighborFinset x, f w +
        ∑ w ∈ G.neighborFinset x ∩ G.neighborFinset y, f w := by
    rw [neighborSum_def, Finset.inter_comm (G.neighborFinset x),
      ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hx, hy]; exact add_left_inj _

private lemma false_of_sum_eq_of_pos_of_zero {A B : Finset V} {f : V → ℕ}
    (hpos : ∀ v : V, 1 ≤ f v) (hsum : ∑ w ∈ A, f w = ∑ w ∈ B, f w)
    (hA : 0 < A.card) (hB : B.card = 0) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hA
  rw [Finset.card_eq_zero.mp hB, Finset.sum_empty] at hsum
  have hle : f a ≤ ∑ w ∈ A, f w := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
  have ha1 := hpos a
  omega

private lemma false_of_sum_sdiff_eq_of_card_add {A B : Finset V} {f : V → ℕ}
    (hdisj : Disjoint A B) (hinj : Function.Injective f) (hpos : ∀ v : V, 1 ≤ f v)
    (hsum : ∑ w ∈ A, f w = ∑ w ∈ B, f w) (hcard : A.card + B.card = 1 ∨ A.card + B.card = 2) :
    False := by
  by_cases hB0 : B.card = 0
  · exact false_of_sum_eq_of_pos_of_zero hpos hsum (by omega) hB0
  · by_cases hA0 : A.card = 0
    · exact false_of_sum_eq_of_pos_of_zero hpos hsum.symm (by omega) hA0
    · have hA1 : A.card = 1 := by omega
      have hB1 : B.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB1
      rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton] at hsum
      have hab : a = b := hinj hsum
      have haA : a ∈ A := ha ▸ Finset.mem_singleton_self a
      have haB : a ∈ B := hab ▸ hb ▸ Finset.mem_singleton_self b
      exact Finset.disjoint_left.mp hdisj haA haB

/-- **Vilfred / Miller--Rodger--Simanjuntak obstruction**: if two vertices `x` and `y` have
open neighborhoods whose symmetric difference has cardinality `1` or `2`, then `G` is not distance
magic. -/
theorem not_isDistanceMagic_of_card_symmDiff_mem {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {x y : V}
    (hcard : (symmDiff (G.neighborFinset x) (G.neighborFinset y)).card = 1 ∨
      (symmDiff (G.neighborFinset x) (G.neighborFinset y)).card = 2) :
    ¬ G.IsDistanceMagic := by
  intro hdm
  obtain ⟨f, hf⟩ := isDistanceMagic_iff.mp hdm
  obtain ⟨k, hk⟩ := hf.exists_magic_constant
  have hsum : ∑ w ∈ G.neighborFinset x \ G.neighborFinset y, f w =
      ∑ w ∈ G.neighborFinset y \ G.neighborFinset x, f w :=
    (neighborSum_eq_iff_sdiff_eq f x y).mp ((hk x).trans (hk y).symm)
  have hsd : (symmDiff (G.neighborFinset x) (G.neighborFinset y)).card =
      (G.neighborFinset x \ G.neighborFinset y).card +
        (G.neighborFinset y \ G.neighborFinset x).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [hsd] at hcard
  exact false_of_sum_sdiff_eq_of_card_add disjoint_sdiff_sdiff hf.injective hf.one_le hsum hcard

/-- Specialization of `not_isDistanceMagic_of_card_symmDiff_mem` to symmetric difference of
cardinality `1`. -/
theorem not_isDistanceMagic_of_card_symmDiff_eq_one {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {x y : V}
    (hcard : (symmDiff (G.neighborFinset x) (G.neighborFinset y)).card = 1) :
    ¬ G.IsDistanceMagic :=
  not_isDistanceMagic_of_card_symmDiff_mem (Or.inl hcard)

/-- Specialization of `not_isDistanceMagic_of_card_symmDiff_mem` to symmetric difference of
cardinality `2`. -/
theorem not_isDistanceMagic_of_card_symmDiff_eq_two {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {x y : V}
    (hcard : (symmDiff (G.neighborFinset x) (G.neighborFinset y)).card = 2) :
    ¬ G.IsDistanceMagic :=
  not_isDistanceMagic_of_card_symmDiff_mem (Or.inr hcard)

/-- **Odd-regular obstruction**: no nonempty finite regular graph of odd degree is distance
magic. -/
theorem IsRegularOfDegree.not_isDistanceMagic_of_odd [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : G.IsRegularOfDegree r)
    (hodd : Odd r) : ¬ G.IsDistanceMagic := by
  intro hdm
  obtain ⟨f, hf⟩ := isDistanceMagic_iff.mp hdm
  obtain ⟨k, _, _, hsum_deg⟩ := hf.exists_sum_neighborSum_eq
  have hdeg_sum : Fintype.card V * r = 2 * #G.edgeFinset := by
    have h := G.sum_degrees_eq_twice_card_edges
    simpa [hr.degree_eq, Finset.sum_const] using h
  have heven_nr : Even (Fintype.card V * r) := ⟨#G.edgeFinset, by omega⟩
  have heven_n : Even (Fintype.card V) := by
    rcases Nat.even_mul.mp heven_nr with h | h
    · exact h
    · exact absurd h (Nat.not_even_iff_odd.mpr hodd)
  have hodd_prod : Odd (r * (Fintype.card V + 1)) := hodd.mul heven_n.add_one
  have hsum_reg : ∑ v : V, G.degree v * f v = r * ∑ v : V, f v := by
    simp_rw [hr.degree_eq, ← Finset.mul_sum]
  rw [hsum_reg] at hsum_deg
  have hmul : (r * (Fintype.card V + 1)) * Fintype.card V = (2 * k) * Fintype.card V := by
    calc
      (r * (Fintype.card V + 1)) * Fintype.card V
          = r * (Fintype.card V * (Fintype.card V + 1)) := by ring
      _ = r * (2 * ∑ v : V, f v) := by rw [hf.two_mul_sum_eq]
      _ = 2 * (r * ∑ v : V, f v) := by ring
      _ = 2 * (k * Fintype.card V) := by rw [hsum_deg]
      _ = (2 * k) * Fintype.card V := by ring
  have hcancel : r * (Fintype.card V + 1) = 2 * k :=
    Nat.mul_right_cancel Fintype.card_pos hmul
  have heven_prod : Even (r * (Fintype.card V + 1)) := ⟨k, by omega⟩
  exact absurd heven_prod (Nat.not_even_iff_odd.mpr hodd_prod)

end Obstructions

/-! ### 4. Cycle Graphs and Wheel Graphs -/

section CycleAndWheel

private lemma card_symmDiff_pair_eq_two {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (symmDiff ({a, b} : Finset α) ({b, c} : Finset α)).card = 2 := by
  have heq : symmDiff ({a, b} : Finset α) ({b, c} : Finset α) = {a, c} := by
    ext z
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : z = a <;> by_cases h2 : z = b <;> by_cases h3 : z = c <;> simp_all
  rw [heq, Finset.card_pair hac]

private lemma exists_card_symmDiff_cycleGraph_eq_two {n : ℕ} (hn : 3 ≤ n) (hn4 : n ≠ 4) :
    ∃ x y : Fin n, (symmDiff ((cycleGraph n).neighborFinset x)
      ((cycleGraph n).neighborFinset y)).card = 2 := by
  by_cases hn3 : n = 3
  · subst hn3
    refine ⟨0, 1, ?_⟩
    rw [cycleGraph_neighborFinset, cycleGraph_neighborFinset]
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = (k + 3) + 2 := ⟨n - 5, by omega⟩
    refine ⟨0, 2, ?_⟩
    rw [cycleGraph_neighborFinset, cycleGraph_neighborFinset]
    have h1v : ((1 : Fin ((k + 3) + 2)) : ℕ) = 1 := by simp
    have h2v : ((2 : Fin ((k + 3) + 2)) : ℕ) = 2 := by
      change 2 % (k + 3 + 2) = 2
      exact Nat.mod_eq_of_lt (by omega)
    have h3v : ((3 : Fin ((k + 3) + 2)) : ℕ) = 3 := by
      change 3 % (k + 3 + 2) = 3
      exact Nat.mod_eq_of_lt (by omega)
    have h01 : ((0 : Fin ((k + 3) + 2)) - 1) = -1 := zero_sub 1
    have h02 : ((0 : Fin ((k + 3) + 2)) + 1) = 1 := zero_add 1
    have h21 : ((2 : Fin ((k + 3) + 2)) - 1) = 1 := Fin.ext <| by
      rw [Fin.sub_val_of_le (show (1 : Fin ((k + 3) + 2)).val ≤
        (2 : Fin ((k + 3) + 2)).val by omega), h2v, h1v]
    have h22 : ((2 : Fin ((k + 3) + 2)) + 1) = 3 := Fin.ext <| by
      rw [Fin.val_add, h2v, h1v, h3v, Nat.mod_eq_of_lt (by omega)]
    have hneg1 : ((-1 : Fin ((k + 3) + 2)) : ℕ) = k + 4 := by
      simp [Fin.val_neg']
    have hne1 : (-1 : Fin ((k + 3) + 2)) ≠ 1 := fun h ↦ by
      have := congrArg Fin.val h; omega
    have hne3 : (-1 : Fin ((k + 3) + 2)) ≠ 3 := fun h ↦ by
      have := congrArg Fin.val h; omega
    have h13 : (1 : Fin ((k + 3) + 2)) ≠ 3 := fun h ↦ by
      have := congrArg Fin.val h; omega
    rw [h01, h02, h21, h22]
    exact card_symmDiff_pair_eq_two hne1 hne3 h13

private lemma card_symmDiff_wheelGraph_some (n : ℕ) (i j : Fin n) :
    (symmDiff ((wheelGraph n).neighborFinset (some i))
      ((wheelGraph n).neighborFinset (some j))).card =
      (symmDiff ((cycleGraph n).neighborFinset i) ((cycleGraph n).neighborFinset j)).card := by
  let emb : Fin n ↪ Option (Fin n) := ⟨some, Option.some_injective _⟩
  have hsd : symmDiff ((wheelGraph n).neighborFinset (some i))
      ((wheelGraph n).neighborFinset (some j)) =
      (symmDiff ((cycleGraph n).neighborFinset i) ((cycleGraph n).neighborFinset j)).map emb := by
    ext x
    rw [wheelGraph_neighborFinset_some, wheelGraph_neighborFinset_some]
    cases x with
    | none => simp [Finset.mem_symmDiff, emb]
    | some k => simp [Finset.mem_symmDiff, emb]
  rw [hsd, Finset.card_map]

/-- Explicit distance magic labeling `![1, 2, 4, 3]` (magic constant `5`) of the `4`-cycle
`cycleGraph 4`. -/
theorem cycleGraph_four_isDistanceMagicLabeling :
    (cycleGraph 4).IsDistanceMagicLabeling ![1, 2, 4, 3] := by
  rw [isDistanceMagicLabeling_iff]
  refine ⟨bijOn_Icc_of_injective ?_ ?_, 5, fun v ↦ ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all
  · rw [neighborSum_def, cycleGraph_neighborFinset]
    fin_cases v <;> (rw [Finset.sum_pair (by decide)]; decide)

/-- A cycle graph `cycleGraph n` with `n ≥ 3` is distance magic if and only if `n = 4`. -/
theorem cycleGraph_isDistanceMagic_iff {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsDistanceMagic ↔ n = 4 := by
  refine ⟨fun hdm ↦ ?_, ?_⟩
  · by_contra hn4
    obtain ⟨x, y, hxy⟩ := exists_card_symmDiff_cycleGraph_eq_two hn hn4
    exact absurd hdm (not_isDistanceMagic_of_card_symmDiff_eq_two hxy)
  · rintro rfl
    exact cycleGraph_four_isDistanceMagicLabeling.isDistanceMagic

/-- Explicit distance magic labeling `Option.elim' 5 ![1, 2, 4, 3]` (magic constant `10`, hub
labeled `5` and rim `![1, 2, 4, 3]`) of the `4`-wheel `wheelGraph 4`. -/
theorem wheelGraph_four_isDistanceMagicLabeling :
    (wheelGraph 4).IsDistanceMagicLabeling (Option.elim' 5 ![1, 2, 4, 3]) := by
  rw [isDistanceMagicLabeling_iff]
  refine ⟨bijOn_Icc_of_injective ?_ ?_, 10, fun x ↦ ?_⟩
  · intro x
    cases x with
    | none => decide
    | some i => fin_cases i <;> decide
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => fin_cases j <;> simp_all
    | some i =>
      cases y with
      | none => fin_cases i <;> simp_all
      | some j =>
        congr 1
        fin_cases i <;> fin_cases j <;> simp_all
  · cases x with
    | none =>
      rw [neighborSum_def, wheelGraph_neighborFinset_none, Finset.sum_map]
      simp [Fin.sum_univ_four]
    | some i =>
      rw [neighborSum_def, wheelGraph_neighborFinset_some, Finset.sum_insert (by simp),
        Finset.sum_map, cycleGraph_neighborFinset]
      fin_cases i <;> (rw [Finset.sum_pair (by decide)]; simp)

/-- A wheel graph `wheelGraph n` with `n ≥ 3` is distance magic if and only if `n = 4`. -/
theorem wheelGraph_isDistanceMagic_iff {n : ℕ} (hn : 3 ≤ n) :
    (wheelGraph n).IsDistanceMagic ↔ n = 4 := by
  refine ⟨fun hdm ↦ ?_, ?_⟩
  · by_contra hn4
    obtain ⟨x, y, hxy⟩ := exists_card_symmDiff_cycleGraph_eq_two hn hn4
    rw [← card_symmDiff_wheelGraph_some n x y] at hxy
    exact absurd hdm (not_isDistanceMagic_of_card_symmDiff_eq_two hxy)
  · rintro rfl
    exact wheelGraph_four_isDistanceMagicLabeling.isDistanceMagic

end CycleAndWheel

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Positive witness on `pathGraph 3`: `![1, 3, 2]` is a distance magic labeling with magic
constant `3`. -/
theorem pathGraph_three_isDistanceMagicLabeling :
    (pathGraph 3).IsDistanceMagicLabeling ![1, 3, 2] := by
  rw [isDistanceMagicLabeling_iff]
  refine ⟨bijOn_Icc_of_injective ?_ ?_, 3, fun v ↦ ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all
  · have hsum : (pathGraph 3).neighborSum ![1, 3, 2] v =
        ∑ w : Fin 3, if (pathGraph 3).Adj v w then ![1, 3, 2] w else 0 := by
      rw [neighborSum_def, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext w; simp [mem_neighborFinset]
    rw [hsum]
    fin_cases v <;> simp [Fin.sum_univ_three, pathGraph_adj]

/-- Positive witness on `pathGraph 3`: `pathGraph 3` is distance magic (despite not being
regular). -/
theorem isDistanceMagic_pathGraph_three : (pathGraph 3).IsDistanceMagic :=
  pathGraph_three_isDistanceMagicLabeling.isDistanceMagic

/-- Positive witness on `Fin 1`: `![1]` is a distance magic labeling of `⊥ : SimpleGraph (Fin 1)`
with magic constant `0`. -/
theorem bot_fin_one_isDistanceMagicLabeling :
    (⊥ : SimpleGraph (Fin 1)).IsDistanceMagicLabeling ![1] := by
  rw [isDistanceMagicLabeling_iff]
  refine ⟨bijOn_Icc_of_injective ?_ ?_, 0, fun v ↦ by simp⟩
  · intro v; fin_cases v; decide
  · intro u v _; exact Subsingleton.elim u v

/-- Positive witness on `Fin 1`: every simple graph on `Fin 1` is distance magic. -/
theorem isDistanceMagic_fin_one (G : SimpleGraph (Fin 1)) : G.IsDistanceMagic :=
  isDistanceMagic_of_subsingleton G

/-- Negative witness on `Fin 2`: the complete graph `K_2` (`1`-regular) is not distance magic. -/
theorem not_isDistanceMagic_top_fin_two : ¬ (⊤ : SimpleGraph (Fin 2)).IsDistanceMagic :=
  (IsRegularOfDegree.top (V := Fin 2)).not_isDistanceMagic_of_odd (by decide)

/-- Positive witness on `cycleGraph 4`: `C_4` is distance magic. -/
theorem isDistanceMagic_cycleGraph_four : (cycleGraph 4).IsDistanceMagic :=
  cycleGraph_four_isDistanceMagicLabeling.isDistanceMagic

/-- Negative witness on `cycleGraph 5`: `C_5` is not distance magic (despite being
`2`-regular). -/
theorem not_isDistanceMagic_cycleGraph_five : ¬ (cycleGraph 5).IsDistanceMagic := by
  rw [cycleGraph_isDistanceMagic_iff (by decide)]
  decide

/-- Positive witness on `wheelGraph 4`: `W_4` is distance magic. -/
theorem isDistanceMagic_wheelGraph_four : (wheelGraph 4).IsDistanceMagic :=
  wheelGraph_four_isDistanceMagicLabeling.isDistanceMagic

/-- Negative witness on `wheelGraph 3`: `W_3` (`≃g K_4`, `3`-regular) is not distance magic. -/
theorem not_isDistanceMagic_wheelGraph_three : ¬ (wheelGraph 3).IsDistanceMagic := by
  rw [(wheelGraphThreeIsoFinFour).isDistanceMagic_iff]
  exact (IsRegularOfDegree.top (V := Fin 4)).not_isDistanceMagic_of_odd (by decide)

end Witnesses

end SimpleGraph
