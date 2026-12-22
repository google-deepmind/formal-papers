module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Impropriety
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.KTree
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic

/-!
# Impropriety Bounds for Complete Multipartite Graphs, Wheels, and Open Conjectures

Upper bounds, exact classifications, and canonical open conjectures for the interval coloring
impropriety `SimpleGraph.intervalColoringImpropriety` (`μ_int(G)`) of finite simple graphs
(Casselgren and Petrosyan, 2021).

## Main declarations

- `SimpleGraph.intervalColoringImpropriety_completeMultipartiteGraph_le`,
  `SimpleGraph.intervalColoringImpropriety_completeMultipartiteGraphFin_le`:
  `μ_int(K_{V₁,…,V_r}) ≤ (r + 1) / 2`.
- `SimpleGraph.intervalColoringImpropriety_wheelGraph_le_two`,
  `SimpleGraph.isIntervalColorable_wheelGraph_iff`,
  `SimpleGraph.intervalColoringImpropriety_wheelGraph_eq_one_iff`,
  `SimpleGraph.intervalColoringImpropriety_wheelGraph_eq_two`:
  `μ_int(W_k) ≤ 2` and `W_k` is interval colorable (`μ_int = 1`) iff `k ∈ {3, 6, 9}` (`k ≥ 3`).
- Canonical open conjectures: `SimpleGraph.MultipartiteImproperIntervalConjecture`,
  `SimpleGraph.TwoTreeImproperIntervalConjecture`,
  `SimpleGraph.OuterplanarImproperIntervalConjecture` (with `_def` and `_iff` lemmas).

## References

* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### Complete multipartite upper bound -/

section CompleteMultipartite

private def multipartiteColorVal {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {V : ι → Type*} (idx : ∀ i, V i → ℤ) (x y : Σ i, V i) : ℤ :=
  if x.1 ∈ S ∧ y.1 ∈ S then idx x.1 x.2 + idx y.1 y.2 + 1
  else if x.1 ∉ S ∧ y.1 ∉ S then -(idx x.1 x.2 + idx y.1 y.2 + 1)
  else if x.1 ∈ S then idx x.1 x.2 - idx y.1 y.2
  else idx y.1 y.2 - idx x.1 x.2

private lemma multipartiteColorVal_symm {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {V : ι → Type*} (idx : ∀ i, V i → ℤ) (x y : Σ i, V i) :
    multipartiteColorVal S idx y x = multipartiteColorVal S idx x y := by
  by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S <;> simp [multipartiteColorVal, hx, hy, add_comm]

private lemma multipartiteColorVal_mm {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {V : ι → Type*} {idx : ∀ i, V i → ℤ} {i j : ι} (u : V i) (v : V j) (hi : i ∈ S)
    (hj : j ∈ S) : multipartiteColorVal S idx ⟨i, u⟩ ⟨j, v⟩ = idx i u + idx j v + 1 := by
  simp [multipartiteColorVal, hi, hj]

private lemma multipartiteColorVal_mn {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {V : ι → Type*} {idx : ∀ i, V i → ℤ} {i j : ι} (u : V i) (v : V j) (hi : i ∈ S)
    (hj : j ∉ S) : multipartiteColorVal S idx ⟨i, u⟩ ⟨j, v⟩ = idx i u - idx j v := by
  simp [multipartiteColorVal, hi, hj]

private lemma multipartiteColorVal_nm {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {V : ι → Type*} {idx : ∀ i, V i → ℤ} {i j : ι} (u : V i) (v : V j) (hi : i ∉ S)
    (hj : j ∈ S) : multipartiteColorVal S idx ⟨i, u⟩ ⟨j, v⟩ = idx j v - idx i u := by
  simp [multipartiteColorVal, hi, hj]

private lemma multipartiteColorVal_nn {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {V : ι → Type*} {idx : ∀ i, V i → ℤ} {i j : ι} (u : V i) (v : V j) (hi : i ∉ S)
    (hj : j ∉ S) : multipartiteColorVal S idx ⟨i, u⟩ ⟨j, v⟩ = -(idx i u + idx j v + 1) := by
  simp [multipartiteColorVal, hi, hj]

/-- **Casselgren--Petrosyan multipartite bound (2021).** Every finite complete multipartite
simple graph `completeMultipartiteGraph V` with `r = Fintype.card ι` parts satisfies
`intervalColoringImpropriety ≤ (r + 1) / 2`. -/
theorem intervalColoringImpropriety_completeMultipartiteGraph_le {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, Finite (V i)] :
    (completeMultipartiteGraph V).intervalColoringImpropriety ≤ (Fintype.card ι + 1) / 2 := by
  classical
  let n := Fintype.card ι
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (n := n / 2) (Nat.div_le_self n 2)
  let e : ∀ i, V i ≃ Fin (Nat.card (V i)) := fun i ↦ Finite.equivFinOfCardEq rfl
  let idx : ∀ i, V i → ℤ := fun i u ↦ ((e i u).val : ℤ)
  have hidx0 : ∀ i u, 0 ≤ idx i u := fun i u ↦ Int.natCast_nonneg _
  have hidx_lt : ∀ i u, idx i u < (Nat.card (V i) : ℤ) := fun i u ↦ Int.ofNat_lt.mpr (e i u).isLt
  have hidx_inj : ∀ i, Function.Injective (idx i) := fun i u₁ u₂ h ↦
    (e i).injective (Fin.ext (Int.ofNat.inj h))
  have hidx_surj : ∀ i {z : ℤ}, 0 ≤ z → z < (Nat.card (V i) : ℤ) → ∃ u, idx i u = z :=
    fun i z hz0 hz1 ↦ ⟨(e i).symm ⟨z.toNat, by omega⟩, by simp [idx]; omega⟩
  let C₀ : (completeMultipartiteGraph V).EdgeLabeling ℤ :=
    EdgeLabeling.mk (fun x y _ ↦ multipartiteColorVal S idx x y)
      (fun x y _ ↦ multipartiteColorVal_symm S idx x y)
  have hget : ∀ (x y : Σ i, V i) (h : (completeMultipartiteGraph V).Adj x y),
      C₀.get x y h = multipartiteColorVal S idx x y := fun _ _ _ ↦ rfl
  let M : ℤ := ∑ i : ι, (Nat.card (V i) : ℤ)
  have hM : ∀ i u, idx i u ≤ M := fun i u ↦ (hidx_lt i u).le.trans
    (Finset.single_le_sum (fun j _ ↦ Int.natCast_nonneg (Nat.card (V j))) (Finset.mem_univ i))
  let lb : ℤ := -(2 * M + 2)
  have hlb : ∀ ed : (completeMultipartiteGraph V).edgeSet, lb ≤ C₀ ed := by
    rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    have hadj : (completeMultipartiteGraph V).Adj ⟨i, u⟩ ⟨j, v⟩ := hs
    change lb ≤ C₀.get ⟨i, u⟩ ⟨j, v⟩ hadj; rw [hget]
    have hx0 := hidx0 i u; have hy0 := hidx0 j v; have hxM := hM i u; have hyM := hM j v
    by_cases hx : i ∈ S <;> by_cases hy : j ∈ S
    · rw [multipartiteColorVal_mm u v hx hy]; omega
    · rw [multipartiteColorVal_mn u v hx hy]; omega
    · rw [multipartiteColorVal_nm u v hx hy]; omega
    · rw [multipartiteColorVal_nn u v hx hy]; omega
  have hord : ∀ x₀ : Σ i, V i, Set.OrdConnected (C₀.incidentColorSet x₀) := by
    rintro ⟨i₀, u₀⟩; rw [Set.ordConnected_def]; rintro c₁ hc₁ c₂ hc₂ z ⟨hz1, hz2⟩
    obtain ⟨⟨j₁, v₁⟩, hj₁, hc₁_eq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc₁
    obtain ⟨⟨j₂, v₂⟩, hj₂, hc₂_eq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc₂
    rw [hget] at hc₁_eq hc₂_eq
    have hj₁_ne : i₀ ≠ j₁ := hj₁; have hj₂_ne : i₀ ≠ j₂ := hj₂
    have ha0 := hidx0 i₀ u₀; have hv₁0 := hidx0 j₁ v₁; have hv₂0 := hidx0 j₂ v₂
    have hv₁lt := hidx_lt j₁ v₁; have hv₂lt := hidx_lt j₂ v₂
    have mk_mem : ∀ (j : ι) (w : V j) (hj : (completeMultipartiteGraph V).Adj ⟨i₀, u₀⟩ ⟨j, w⟩),
        multipartiteColorVal S idx ⟨i₀, u₀⟩ ⟨j, w⟩ = z → z ∈ C₀.incidentColorSet ⟨i₀, u₀⟩ :=
      fun j w hj hw ↦ EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨⟨j, w⟩, hj, hw⟩
    by_cases hi₀ : i₀ ∈ S
    · by_cases hza : idx i₀ u₀ + 1 ≤ z
      · have hj₂S : j₂ ∈ S := by
          by_contra hN; rw [multipartiteColorVal_mn u₀ v₂ hi₀ hN] at hc₂_eq; omega
        rw [multipartiteColorVal_mm u₀ v₂ hi₀ hj₂S] at hc₂_eq
        obtain ⟨w, hw⟩ := hidx_surj j₂ (z := z - idx i₀ u₀ - 1) (by omega) (by omega)
        exact mk_mem j₂ w hj₂_ne (by rw [multipartiteColorVal_mm u₀ w hi₀ hj₂S, hw]; omega)
      · have hj₁N : j₁ ∉ S := fun hS ↦ by
          rw [multipartiteColorVal_mm u₀ v₁ hi₀ hS] at hc₁_eq; omega
        rw [multipartiteColorVal_mn u₀ v₁ hi₀ hj₁N] at hc₁_eq
        obtain ⟨w, hw⟩ := hidx_surj j₁ (z := idx i₀ u₀ - z) (by omega) (by omega)
        exact mk_mem j₁ w hj₁_ne (by rw [multipartiteColorVal_mn u₀ w hi₀ hj₁N, hw]; omega)
    · by_cases hza : -idx i₀ u₀ ≤ z
      · have hj₂S : j₂ ∈ S := by
          by_contra hN; rw [multipartiteColorVal_nn u₀ v₂ hi₀ hN] at hc₂_eq; omega
        rw [multipartiteColorVal_nm u₀ v₂ hi₀ hj₂S] at hc₂_eq
        obtain ⟨w, hw⟩ := hidx_surj j₂ (z := z + idx i₀ u₀) (by omega) (by omega)
        exact mk_mem j₂ w hj₂_ne (by rw [multipartiteColorVal_nm u₀ w hi₀ hj₂S, hw]; omega)
      · have hj₁N : j₁ ∉ S := fun hS ↦ by
          rw [multipartiteColorVal_nm u₀ v₁ hi₀ hS] at hc₁_eq; omega
        rw [multipartiteColorVal_nn u₀ v₁ hi₀ hj₁N] at hc₁_eq
        obtain ⟨w, hw⟩ := hidx_surj j₁ (z := -z - idx i₀ u₀ - 1) (by omega) (by omega)
        exact mk_mem j₁ w hj₁_ne (by rw [multipartiteColorVal_nn u₀ w hi₀ hj₁N, hw]; omega)
  have hmult : ∀ (x₀ : Σ i, V i) (c : ℤ), (C₀.incidentColorNeighbors x₀ c).Finite ∧
        (C₀.incidentColorNeighbors x₀ c).ncard ≤ (n + 1) / 2 := by
    rintro ⟨i₀, u₀⟩ c; refine ⟨C₀.finite_incidentColorNeighbors_of_finite ⟨i₀, u₀⟩ c, ?_⟩
    let N := C₀.incidentColorNeighbors ⟨i₀, u₀⟩ c
    have hinj : Set.InjOn Sigma.fst N := by
      rintro ⟨j₁, v₁⟩ hv₁ ⟨j₂, v₂⟩ hv₂ heq; dsimp only at heq; subst heq
      obtain ⟨_, hc₁⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hv₁
      obtain ⟨_, hc₂⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hv₂
      rw [hget] at hc₁ hc₂
      have heqidx : idx j₁ v₁ = idx j₁ v₂ := by
        by_cases hi₀ : i₀ ∈ S <;> by_cases hj₁ : j₁ ∈ S <;>
          simp [multipartiteColorVal, hi₀, hj₁] at hc₁ hc₂ <;> omega
      exact congrArg (Sigma.mk j₁) (hidx_inj j₁ heqidx)
    let P : Prop := if i₀ ∈ S then idx i₀ u₀ + 1 ≤ c else -idx i₀ u₀ ≤ c
    let T : Finset ι := if P then S else Finset.univ \ S
    have hsub : Sigma.fst '' N ⊆ (T : Set ι) := by
      rintro j ⟨⟨j', v'⟩, hv', rfl⟩
      obtain ⟨_, hc'⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hv'; rw [hget] at hc'
      have hv'0 := hidx0 j' v'
      have hiff : j' ∈ S ↔ P := by
        by_cases hi₀ : i₀ ∈ S <;> by_cases hj' : j' ∈ S <;>
          simp [multipartiteColorVal, P, hi₀, hj'] at hc' ⊢ <;> omega
      by_cases hP : P <;> simp [T, hP, hiff]
    have hTcard : T.card ≤ (n + 1) / 2 := by
      have hSc : (Finset.univ \ S).card = n - n / 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
      by_cases hP : P <;> simp only [T, hP, ↓reduceIte] <;> omega
    calc N.ncard = (Sigma.fst '' N).ncard := (Set.InjOn.ncard_image hinj).symm
      _ ≤ (T : Set ι).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ (n + 1) / 2 := hTcard
  exact intervalColoringImpropriety_le (IsImproperIntervalColoring.of_int C₀ lb hlb hord hmult)

/-- **Casselgren--Petrosyan multipartite bound** specialized to `completeMultipartiteGraphFin p`
on `Σ i : Fin r, Fin (p i)`. -/
theorem intervalColoringImpropriety_completeMultipartiteGraphFin_le {r : ℕ} (p : Fin r → ℕ) :
    (completeMultipartiteGraphFin p).intervalColoringImpropriety ≤ (r + 1) / 2 := by
  simpa only [Fintype.card_fin] using
    intervalColoringImpropriety_completeMultipartiteGraph_le (fun i : Fin r ↦ Fin (p i))

end CompleteMultipartite

/-! ### Wheel graph bounds and interval-colorability classification -/

section WheelGraphs

private lemma fin_val_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (1 : Fin k).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_adj_iff_succ_or {k : ℕ} [NeZero k] (hk : 3 ≤ k) {i j : Fin k} :
    (cycleGraph k).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  rw [cycleGraph_adj']; have h1 := fin_val_one hk
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · right; exact (eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))).trans (add_comm 1 j)
    · left; exact (eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))).trans (add_comm 1 i)
  · rcases h with rfl | rfl <;> [right; left] <;> rw [add_sub_cancel_left, h1]

private lemma not_succ_and_pred_fin {k : ℕ} [NeZero k] (hk : 3 ≤ k) {i j : Fin k} :
    ¬ (j = i + 1 ∧ i = j + 1) := by
  rintro ⟨rfl, h⟩
  have h2 : (1 : Fin k) + 1 = 0 := add_left_cancel (calc
    i + ((1 : Fin k) + 1) = (i + 1) + 1 := (add_assoc i 1 1).symm
    _ = i + 0 := by rw [← h, add_zero])
  have hv := congrArg Fin.val h2; have h1 := fin_val_one hk
  rw [Fin.val_add, Fin.val_zero, h1, Nat.mod_eq_of_lt (by omega : 1 + 1 < k)] at hv; omega

private lemma fin_sub_one_val {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (i - 1).val = if i.val = 0 then k - 1 else i.val - 1 := by
  have h1 := fin_val_one hk; by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext (by simp [hi]); subst hi0
    rw [Fin.val_zero, ite_eq_left rfl,
      Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by rw [Fin.val_zero, h1]; omega)),
      Fin.val_zero, h1, add_zero]
  · rw [ite_eq_right hi, Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [h1]; omega)), h1]

private lemma wheelGraph_adj_pred {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (wheelGraph k).Adj (some i) (some (i - 1)) :=
  (wheelGraph_adj_some_some k i (i - 1)).mpr
    ((cycleGraph_adj_iff_succ_or hk).mpr (Or.inr (sub_add_cancel i 1).symm))

private lemma wheelGraph_adj_succ {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (wheelGraph k).Adj (some i) (some (i + 1)) :=
  (wheelGraph_adj_some_some k i (i + 1)).mpr ((cycleGraph_adj_iff_succ_or hk).mpr (Or.inl rfl))

private lemma wheelGraph_neighbor_mem {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k)
    (w : Option (Fin k)) (hw : (wheelGraph k).Adj (some i) w) :
    w = none ∨ w = some (i - 1) ∨ w = some (i + 1) := by
  rcases w with _ | j
  · exact Or.inl rfl
  · rw [wheelGraph_adj_some_some, cycleGraph_adj_iff_succ_or hk] at hw
    rcases hw with rfl | rfl <;> [exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl (by simp))]

private def wheelColoring (k : ℕ) [NeZero k] (hk : 3 ≤ k) (s r : Fin k → ℕ) :
    (wheelGraph k).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y _ ↦ match x, y with
      | none, some i => s i
      | some i, none => s i
      | some i, some j => if j = i + 1 then r i else r j
      | none, none => 0)
    (fun x y h ↦ by
      rcases x with _ | i <;> rcases y with _ | j
      · exact False.elim h
      · rfl
      · rfl
      · rw [wheelGraph_adj_some_some, cycleGraph_adj_iff_succ_or hk] at h
        rcases h with rfl | rfl
        · have hne : i ≠ i + 1 + 1 := fun h' ↦ not_succ_and_pred_fin hk ⟨rfl, h'⟩; simp [hne]
        · have hne : j ≠ j + 1 + 1 := fun h' ↦ not_succ_and_pred_fin hk ⟨rfl, h'⟩; simp [hne])

private lemma wheelColoring_none_some {k : ℕ} [NeZero k] (hk : 3 ≤ k) (s r : Fin k → ℕ)
    (i : Fin k) : (wheelColoring k hk s r).get none (some i) (wheelGraph_adj_none_some k i) = s i :=
  rfl

private lemma wheelColoring_some_none {k : ℕ} [NeZero k] (hk : 3 ≤ k) (s r : Fin k → ℕ)
    (i : Fin k) : (wheelColoring k hk s r).get (some i) none (wheelGraph_adj_some_none k i) = s i :=
  rfl

private lemma wheelColoring_rim_succ {k : ℕ} [NeZero k] (hk : 3 ≤ k) (s r : Fin k → ℕ)
    (i : Fin k) :
    (wheelColoring k hk s r).get (some i) (some (i + 1)) (wheelGraph_adj_succ hk i) = r i :=
  ite_eq_left rfl

private lemma wheelColoring_rim_pred {k : ℕ} [NeZero k] (hk : 3 ≤ k) (s r : Fin k → ℕ)
    (i : Fin k) :
    (wheelColoring k hk s r).get (some i) (some (i - 1)) (wheelGraph_adj_pred hk i) = r (i - 1) :=
  ite_eq_right fun h' ↦ not_succ_and_pred_fin hk ⟨h', (sub_add_cancel i 1).symm⟩

private def wheelSpokeColor (k : ℕ) (i : Fin k) : ℕ := min i.val (k - 1 - i.val)

private def wheelRimColor (k : ℕ) (i : Fin k) : ℕ :=
  if i.val = k - 1 then 1 else if 2 * i.val + 1 ≤ k - 1 then i.val + 1 else k - 2 - i.val

private lemma wheelRim_pattern {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    let x := wheelRimColor k (i - 1); let y := wheelSpokeColor k i; let z := wheelRimColor k i
    (x = y ∧ z = y + 1) ∨ (x = z ∧ z = y + 1) ∨
      (x = y ∧ y = z + 1) ∨ (x = y + 1 ∧ y = z + 1) := by
  dsimp only [wheelRimColor, wheelSpokeColor]; rw [fin_sub_one_val hk i]
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0, hi0, ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 = k - 1))]
    split_ifs <;> omega
  · by_cases hik : i.val = k - 1
    · rw [ite_eq_right hi0, hik, ite_eq_left rfl, ite_eq_right (by omega : ¬ (k - 1 - 1 = k - 1))]
      split_ifs <;> omega
    · have hlt : i.val < k := i.isLt
      rw [ite_eq_right hi0, ite_eq_right hik, ite_eq_right (by omega : ¬ (i.val - 1 = k - 1))]
      split_ifs <;> omega

private lemma ncard_le_two_of_mem_pair {α : Type*} {S : Set α} {a b : α}
    (h : ∀ w ∈ S, w = a ∨ w = b) : S.ncard ≤ 2 := by
  have hsub : S ⊆ ({a, b} : Set α) := h
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

private lemma ordConnected_triple_of_step {x y z : ℕ}
    (h : (x = y ∧ z = y + 1) ∨ (x = z ∧ z = y + 1) ∨
      (x = y ∧ y = z + 1) ∨ (x = y + 1 ∧ y = z + 1)) :
    Set.OrdConnected ({x, y, z} : Set ℕ) := by
  have hIcc : ({x, y, z} : Set ℕ) = Set.Icc (min x (min y z)) (max x (max y z)) := by
    ext c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [hIcc]; exact Set.ordConnected_Icc

/-- **Casselgren--Petrosyan wheel bound (2021).** For every `k ≥ 3`, the wheel graph
`wheelGraph k` (`W_k` on `k + 1` vertices) satisfies `intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_wheelGraph_le_two {k : ℕ} (hk : 3 ≤ k) :
    (wheelGraph k).intervalColoringImpropriety ≤ 2 := by
  let _ : NeZero k := ⟨by omega⟩
  let C := wheelColoring k hk (wheelSpokeColor k) (wheelRimColor k)
  refine intervalColoringImpropriety_le (C := C) ⟨fun v ↦ ?_, fun v c ↦ ?_⟩
  · rcases v with _ | i
    · have hnone : C.incidentColorSet none = Set.Icc 0 ((k - 1) / 2) := by
        ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc, Nat.zero_le, true_and]
        refine ⟨?_, fun hc ↦ ⟨some ⟨c, by omega⟩, wheelGraph_adj_none_some k _,
          by rw [wheelColoring_none_some]; dsimp only [wheelSpokeColor]; omega⟩⟩
        rintro ⟨_ | i, hw, rfl⟩
        · exact False.elim hw
        · rw [wheelColoring_none_some]; dsimp only [wheelSpokeColor]; omega
      rw [hnone]; exact Set.ordConnected_Icc
    · have hs := wheelColoring_some_none hk (wheelSpokeColor k) (wheelRimColor k) i
      have hrp := wheelColoring_rim_succ hk (wheelSpokeColor k) (wheelRimColor k) i
      have hrm := wheelColoring_rim_pred hk (wheelSpokeColor k) (wheelRimColor k) i
      have hset : C.incidentColorSet (some i) =
          {wheelRimColor k (i - 1), wheelSpokeColor k i, wheelRimColor k i} := by
        ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨w, hw, he⟩ ↦ ?_, fun hc ↦ ?_⟩
        · subst he; rcases wheelGraph_neighbor_mem hk i w hw with rfl | rfl | rfl
          · exact Or.inr (Or.inl hs)
          · exact Or.inl hrm
          · exact Or.inr (Or.inr hrp)
        · rcases hc with rfl | rfl | rfl
          · exact ⟨some (i - 1), wheelGraph_adj_pred hk i, hrm⟩
          · exact ⟨none, wheelGraph_adj_some_none k i, hs⟩
          · exact ⟨some (i + 1), wheelGraph_adj_succ hk i, hrp⟩
      rw [hset]; exact ordConnected_triple_of_step (wheelRim_pattern hk i)
  · refine ⟨C.finite_incidentColorNeighbors_of_finite v c, ?_⟩
    rcases v with _ | i
    · by_cases hck : k ≤ c
      · have hemp : C.incidentColorNeighbors none c = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
            obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hw
            rcases w with _ | i
            · exact False.elim hadj
            · rw [wheelColoring_none_some] at heq; dsimp only [wheelSpokeColor] at heq
              have := i.isLt; omega
        rw [hemp, Set.ncard_empty]; exact Nat.zero_le 2
      · refine ncard_le_two_of_mem_pair (a := some ⟨c, by omega⟩)
          (b := some ⟨k - 1 - c, by omega⟩) fun w hw ↦ ?_
        obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hw
        rcases w with _ | i
        · exact False.elim hadj
        · rw [wheelColoring_none_some] at heq; dsimp only [wheelSpokeColor] at heq
          simp only [Option.some.injEq, Fin.ext_iff]; omega
    · have hs := wheelColoring_some_none hk (wheelSpokeColor k) (wheelRimColor k) i
      have hrp := wheelColoring_rim_succ hk (wheelSpokeColor k) (wheelRimColor k) i
      have hrm := wheelColoring_rim_pred hk (wheelSpokeColor k) (wheelRimColor k) i
      have hnot3 : ¬ (wheelRimColor k (i - 1) = c ∧
          wheelSpokeColor k i = c ∧ wheelRimColor k i = c) := by
        rintro ⟨h1, h2, h3⟩
        rcases wheelRim_pattern hk i with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
      have hmem : ∀ w ∈ C.incidentColorNeighbors (some i) c,
          (w = none ∧ wheelSpokeColor k i = c) ∨
          (w = some (i - 1) ∧ wheelRimColor k (i - 1) = c) ∨
          (w = some (i + 1) ∧ wheelRimColor k i = c) := fun w hw ↦ by
        obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hw
        rcases wheelGraph_neighbor_mem hk i w hadj with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, hs ▸ heq⟩
        · exact Or.inr (Or.inl ⟨rfl, hrm ▸ heq⟩)
        · exact Or.inr (Or.inr ⟨rfl, hrp ▸ heq⟩)
      by_cases h1 : wheelRimColor k (i - 1) = c
      · by_cases h2 : wheelSpokeColor k i = c
        · refine ncard_le_two_of_mem_pair (a := none) (b := some (i - 1)) fun w hw ↦ ?_
          rcases hmem w hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h3⟩ <;>
            [exact Or.inl rfl; exact Or.inr rfl; exact False.elim (hnot3 ⟨h1, h2, h3⟩)]
        · refine ncard_le_two_of_mem_pair (a := some (i - 1)) (b := some (i + 1)) fun w hw ↦ ?_
          rcases hmem w hw with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            [exact False.elim (h2 h); exact Or.inl rfl; exact Or.inr rfl]
      · refine ncard_le_two_of_mem_pair (a := none) (b := some (i + 1)) fun w hw ↦ ?_
        rcases hmem w hw with ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ <;>
          [exact Or.inl rfl; exact False.elim (h1 h); exact Or.inr rfl]

private lemma isIntervalColorable_wheelGraph_of_arrays {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (s r : Fin k → ℕ)
    (hs_range : ∀ i : Fin k, 1 ≤ s i ∧ s i ≤ k) (hs_inj : Function.Injective s)
    (hr_range : ∀ i : Fin k, 1 ≤ r i ∧ r i ≤ k)
    (hlocal : ∀ i : Fin k, let a := min (r (i - 1)) (min (s i) (r i))
      r (i - 1) ≠ s i ∧ s i ≠ r i ∧ r (i - 1) ≠ r i ∧
      r (i - 1) ≤ a + 2 ∧ s i ≤ a + 2 ∧ r i ≤ a + 2) :
    (wheelGraph k).IsIntervalColorable := by
  let C := wheelColoring k hk s r
  have hs_surj : ∀ c : ℕ, 1 ≤ c → c ≤ k → ∃ i : Fin k, s i = c := by
    have hsub : Finset.univ.image s ⊆ Finset.Ico 1 (1 + k) := fun c hc ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_Ico.mpr ⟨(hs_range i).1, by have := (hs_range i).2; omega⟩
    have hcard : (Finset.Ico 1 (1 + k)).card ≤ (Finset.univ.image s).card := by
      rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ, Fintype.card_fin,
        Nat.card_Ico]; omega
    intro c hc1 hck
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
      ((Finset.eq_of_subset_of_card_le hsub hcard) ▸ Finset.mem_Ico.mpr ⟨hc1, by omega⟩)
    exact ⟨i, hi⟩
  refine ⟨k, by omega, C, ?_, ⟨1, ?_⟩, fun v ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ heq
    rw [← EdgeLabeling.get_eq C v w₁ h₁, ← EdgeLabeling.get_eq C v w₂ h₂] at heq
    rcases v with _ | i
    · rcases w₁ with _ | i₁ <;> rcases w₂ with _ | i₂
      · exact False.elim h₁
      · exact False.elim h₁
      · exact False.elim h₂
      · rw [wheelColoring_none_some, wheelColoring_none_some] at heq
        exact congrArg some (hs_inj heq)
    · have hs := wheelColoring_some_none hk s r i
      have hrp := wheelColoring_rim_succ hk s r i; have hrm := wheelColoring_rim_pred hk s r i
      obtain ⟨hne1, hne2, hne3, _⟩ := hlocal i
      rcases wheelGraph_neighbor_mem hk i w₁ h₁ with rfl | rfl | rfl <;>
        rcases wheelGraph_neighbor_mem hk i w₂ h₂ with rfl | rfl | rfl
      · rfl
      · rw [hs, hrm] at heq; exact False.elim (hne1 heq.symm)
      · rw [hs, hrp] at heq; exact False.elim (hne2 heq)
      · rw [hrm, hs] at heq; exact False.elim (hne1 heq)
      · rfl
      · rw [hrm, hrp] at heq; exact False.elim (hne3 heq)
      · rw [hrp, hs] at heq; exact False.elim (hne2 heq.symm)
      · rw [hrp, hrm] at heq; exact False.elim (hne3 heq.symm)
      · rfl
  · ext c; simp only [Set.mem_Ico]; constructor
    · rintro ⟨⟨ed, hed⟩, rfl⟩; induction ed using Sym2.ind with | _ x y =>
      have hadj : (wheelGraph k).Adj x y := hed
      change 1 ≤ C.get x y hadj ∧ C.get x y hadj < 1 + k
      rcases x with _ | i <;> rcases y with _ | j
      · exact False.elim hadj
      · rw [wheelColoring_none_some]; have := hs_range j; omega
      · rw [wheelColoring_some_none]; have := hs_range i; omega
      · change 1 ≤ (if j = i + 1 then r i else r j) ∧ (if j = i + 1 then r i else r j) < 1 + k
        split_ifs <;> [have := hr_range i; have := hr_range j] <;> omega
    · rintro ⟨hc1, hck⟩; obtain ⟨i, hi⟩ := hs_surj c hc1 (by omega)
      exact ⟨⟨s(none, some i), wheelGraph_adj_none_some k i⟩, hi⟩
  · rcases v with _ | i
    · have hset : C.incidentColorSet none = Set.Ico 1 (1 + k) := by
        ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Ico]; constructor
        · rintro ⟨_ | i, hw, rfl⟩
          · exact False.elim hw
          · rw [wheelColoring_none_some]; have := hs_range i; omega
        · rintro ⟨hc1, hck⟩; obtain ⟨i, hi⟩ := hs_surj c hc1 (by omega)
          exact ⟨some i, wheelGraph_adj_none_some k i, hi⟩
      rw [hset]; exact Set.ordConnected_Ico
    · have hs := wheelColoring_some_none hk s r i
      have hrp := wheelColoring_rim_succ hk s r i; have hrm := wheelColoring_rim_pred hk s r i
      obtain ⟨hne1, hne2, hne3, ha1, ha2, ha3⟩ := hlocal i
      let a := min (r (i - 1)) (min (s i) (r i)); let S : Finset ℕ := {r (i - 1), s i, r i}
      have hS_eq : S = Finset.Icc a (a + 2) := Finset.eq_of_subset_of_card_le
        (fun c hc ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
          simp only [Finset.mem_Icc]
          rcases hc with rfl | rfl | rfl <;> dsimp only [a] at * <;> omega)
        (by rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]), Finset.card_pair hne2,
          Nat.card_Icc]; omega)
      have hset : C.incidentColorSet (some i) = Set.Icc a (a + 2) := by
        rw [← Finset.coe_Icc, ← hS_eq]
        ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, S, Finset.coe_insert,
          Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨w, hw, he⟩ ↦ ?_, fun hc ↦ ?_⟩
        · subst he; rcases wheelGraph_neighbor_mem hk i w hw with rfl | rfl | rfl
          · exact Or.inr (Or.inl hs)
          · exact Or.inl hrm
          · exact Or.inr (Or.inr hrp)
        · rcases hc with rfl | rfl | rfl
          · exact ⟨some (i - 1), wheelGraph_adj_pred hk i, hrm⟩
          · exact ⟨none, wheelGraph_adj_some_none k i, hs⟩
          · exact ⟨some (i + 1), wheelGraph_adj_succ hk i, hrp⟩
      rw [hset]; exact Set.ordConnected_Icc

private lemma isIntervalColorable_wheelGraph_three : (wheelGraph 3).IsIntervalColorable :=
  isIntervalColorable_wheelGraph_of_arrays (k := 3) (by decide) ![1, 2, 3] ![3, 1, 2]
    (by decide) (by decide) (by decide) (by decide)

private lemma isIntervalColorable_wheelGraph_six : (wheelGraph 6).IsIntervalColorable :=
  isIntervalColorable_wheelGraph_of_arrays (k := 6) (by decide) ![1, 5, 6, 4, 2, 3]
    ![3, 4, 5, 3, 1, 2] (by decide) (by decide) (by decide) (by decide)

private lemma isIntervalColorable_wheelGraph_nine : (wheelGraph 9).IsIntervalColorable :=
  isIntervalColorable_wheelGraph_of_arrays (k := 9) (by decide) ![1, 3, 5, 7, 9, 8, 4, 6, 2]
    ![2, 4, 6, 8, 7, 6, 5, 4, 3] (by decide) (by decide) (by decide) (by decide)

private lemma arc_first_ge {g : ℕ → ℤ} {L : ℕ} {c : ℤ}
    (hstep : ∀ t < L, g (t + 1) - g t ≤ 2) (h0 : g 0 < c) (hL : c ≤ g L) :
    ∃ t : ℕ, 0 < t ∧ t ≤ L ∧ g (t - 1) < c ∧ c ≤ g t ∧ g t ≤ g (t - 1) + 2 := by
  let S := (Finset.range (L + 1)).filter fun t ↦ c ≤ g t
  have hS : S.Nonempty := ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hL⟩⟩
  let t := S.min' hS
  have ht_mem := Finset.min'_mem S hS
  have ht_lt : t < L + 1 := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
  have ht_ge : c ≤ g t := (Finset.mem_filter.mp ht_mem).2
  have ht0 : 0 < t := by
    by_contra h0'; have hteq : t = 0 := (by omega); rw [hteq] at ht_ge; omega
  have hprev : g (t - 1) < c := by
    by_contra hle
    have := Finset.min'_le S (t - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩); omega
  have hs := hstep (t - 1) (by omega); rw [show (t - 1) + 1 = t by omega] at hs
  exact ⟨t, ht0, by omega, hprev, ht_ge, by omega⟩

private lemma arc_hits_pair {g : ℕ → ℤ} {L : ℕ} {a : ℤ}
    (hstep : ∀ t < L, g (t + 1) - g t ≤ 2) (h0 : g 0 < a) (hL : a + 1 < g L) :
    ∃ t : ℕ, 0 < t ∧ t < L ∧ (g t = a ∨ g t = a + 1) := by
  obtain ⟨t, ht0, htL, hprev, hge, hup⟩ := arc_first_ge hstep h0 (by omega : a ≤ g L)
  have ht_lt : t < L := by
    by_contra hge'; have hteq : t = L := (by omega); rw [hteq] at hprev hup; omega
  exact ⟨t, ht0, ht_lt, by omega⟩

private lemma arc_avoids_hits_neighbors {g : ℕ → ℤ} {L : ℕ} {c : ℤ}
    (hstep : ∀ t < L, g (t + 1) - g t ≤ 2) (h0 : g 0 < c) (hL : c < g L)
    (havoid : ∀ t ≤ L, g t ≠ c) : (∃ t ≤ L, g t = c - 1) ∧ (∃ t ≤ L, g t = c + 1) := by
  obtain ⟨t, ht0, htL, hprev, hge, hup⟩ := arc_first_ge hstep h0 (by omega : c ≤ g L)
  have hne : g t ≠ c := havoid t htL; exact ⟨⟨t - 1, by omega, by omega⟩, ⟨t, htL, by omega⟩⟩

private lemma wheel_parity_neg {k : ℕ} {x u : ℤ → ℕ} (B : ℤ) (_hB0 : B ≤ 0)
    (hB : ∀ c < B, x c = 0)
    (hcnt : ∀ c : ℤ, x (c - 2) + x (c - 1) + x c = (if 0 ≤ c ∧ c < k then 1 else 0) + 2 * u c) :
    ∀ c < 0, x c % 2 = 0 := by
  have hind : ∀ n : ℕ, B + (n : ℤ) < 0 → x (B + (n : ℤ)) % 2 = 0 := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn; let c := B + (n : ℤ); have h1 := hcnt c
    rw [ite_eq_right (by omega : ¬ (0 ≤ c ∧ c < (k : ℤ))), zero_add] at h1
    have hev1 : x (c - 1) % 2 = 0 := by
      by_cases hc1 : c - 1 < B
      · simp [hB _ hc1]
      · rw [show c - 1 = B + ((n - 1 : ℕ) : ℤ) by omega]; exact ih (n - 1) (by omega) (by omega)
    have hev2 : x (c - 2) % 2 = 0 := by
      by_cases hc2 : c - 2 < B
      · simp [hB _ hc2]
      · rw [show c - 2 = B + ((n - 2 : ℕ) : ℤ) by omega]; exact ih (n - 2) (by omega) (by omega)
    change x c % 2 = 0; omega
  intro c hc; by_cases hcB : c < B
  · simp [hB c hcB]
  · rw [show c = B + ((c - B).toNat : ℤ) by omega]; exact hind (c - B).toNat (by omega)

private lemma wheel_parity_mid {k : ℕ} {x u : ℤ → ℕ}
    (hcnt : ∀ c : ℤ, x (c - 2) + x (c - 1) + x c = (if 0 ≤ c ∧ c < k then 1 else 0) + 2 * u c)
    (hneg : ∀ c < 0, x c % 2 = 0) :
    ∀ n : ℕ, n < k → x (n : ℤ) % 2 = if n % 3 = 0 then 1 else 0 := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro hnk; have h1 := hcnt (n : ℤ)
  rw [ite_eq_left ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr hnk⟩] at h1
  rcases n with _ | _ | _ | n
  · have := hneg (-1) (by omega); have := hneg (-2) (by omega); norm_num at h1 ⊢; omega
  · have := hneg (-1) (by omega); have h0 := ih 0 (by omega) (by omega); norm_num at h1 h0 ⊢; omega
  · have h0 := ih 0 (by omega) (by omega); have h1' := ih 1 (by omega) (by omega)
    norm_num at h1 h0 h1' ⊢; omega
  · have ha := ih (n + 1) (by omega) (by omega); have hb := ih (n + 2) (by omega) (by omega)
    rw [show ((n + 3 : ℕ) : ℤ) - 2 = ((n + 1 : ℕ) : ℤ) by omega,
      show ((n + 3 : ℕ) : ℤ) - 1 = ((n + 2 : ℕ) : ℤ) by omega] at h1
    split_ifs at ha hb ⊢ <;> omega

private lemma wheel_parity_ge {k : ℕ} {x u : ℤ → ℕ} (T : ℤ) (_hTk : (k : ℤ) ≤ T)
    (hT : ∀ c, T < c → x c = 0)
    (hcnt : ∀ c : ℤ, x (c - 2) + x (c - 1) + x c = (if 0 ≤ c ∧ c < k then 1 else 0) + 2 * u c) :
    ∀ c : ℤ, (k : ℤ) - 2 ≤ c → x c % 2 = 0 := by
  have hind : ∀ n : ℕ, (k : ℤ) - 2 ≤ T - (n : ℤ) → x (T - (n : ℤ)) % 2 = 0 := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn; let c := T - (n : ℤ); have h1 := hcnt (c + 2)
    rw [ite_eq_right (by omega : ¬ (0 ≤ c + 2 ∧ c + 2 < (k : ℤ))), zero_add,
      show (c + 2) - 1 = c + 1 by omega, show (c + 2) - 2 = c by omega] at h1
    have hev1 : x (c + 1) % 2 = 0 := by
      by_cases hc1 : T < c + 1
      · simp [hT _ hc1]
      · rw [show c + 1 = T - ((n - 1 : ℕ) : ℤ) by omega]; exact ih (n - 1) (by omega) (by omega)
    have hev2 : x (c + 2) % 2 = 0 := by
      by_cases hc2 : T < c + 2
      · simp [hT _ hc2]
      · rw [show c + 2 = T - ((n - 2 : ℕ) : ℤ) by omega]; exact ih (n - 2) (by omega) (by omega)
    change x c % 2 = 0; omega
  intro c hc; by_cases hcT : T < c
  · simp [hT c hcT]
  · rw [show c = T - ((T - c).toNat : ℤ) by omega]; exact hind (T - c).toNat (by omega)

private lemma wheel_sum_Ico_mod3 (x : ℤ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ c ∈ Finset.Ico 4 (3 * n + 3), x (c : ℤ) =
      (∑ j ∈ Finset.Ico 1 (n + 1), (x ((3 * j + 1 : ℕ) : ℤ) + x ((3 * j + 2 : ℕ) : ℤ))) +
        ∑ j ∈ Finset.Ico 2 (n + 1), x ((3 * j : ℕ) : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ico_succ_top (by omega : 4 ≤ 5), Finset.sum_Ico_succ_top (by omega : 4 ≤ 4),
      Finset.Ico_self, Finset.sum_empty, zero_add, Finset.sum_Ico_succ_top (by omega : 1 ≤ 1),
      Finset.Ico_self, Finset.sum_empty, zero_add, Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ n hn ih =>
    have hsplit := (Finset.sum_Ico_consecutive (fun c ↦ x (c : ℤ))
      (by omega : 4 ≤ 3 * n + 3) (by omega : 3 * n + 3 ≤ 3 * n + 6)).symm
    have htail : ∑ c ∈ Finset.Ico (3 * n + 3) (3 * n + 6), x (c : ℤ) =
        x ((3 * n + 3 : ℕ) : ℤ) + x ((3 * n + 4 : ℕ) : ℤ) + x ((3 * n + 5 : ℕ) : ℤ) := by
      rw [Finset.sum_Ico_succ_top (by omega : 3 * n + 3 ≤ 3 * n + 5),
        Finset.sum_Ico_succ_top (by omega : 3 * n + 3 ≤ 3 * n + 4),
        Finset.sum_Ico_succ_top (by omega : 3 * n + 3 ≤ 3 * n + 3),
        Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [show 3 * (n + 1) + 3 = 3 * n + 6 by omega, hsplit, ih, htail,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
      Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 1),
      show ((3 * (n + 1) : ℕ) : ℤ) = ((3 * n + 3 : ℕ) : ℤ) by omega,
      show ((3 * (n + 1) + 1 : ℕ) : ℤ) = ((3 * n + 4 : ℕ) : ℤ) by omega,
      show ((3 * (n + 1) + 2 : ℕ) : ℤ) = ((3 * n + 5 : ℕ) : ℤ) by omega]
    omega

private lemma wheel_sum_countVal_le {k : ℕ} (m : Fin k → ℤ) (S : Finset ℤ) :
    ∑ c ∈ S, (Finset.univ.filter fun i : Fin k ↦ m i = c).card ≤ k := by
  calc ∑ c ∈ S, (Finset.univ.filter fun i : Fin k ↦ m i = c).card
      = ∑ i : Fin k, ∑ c ∈ S, (if m i = c then 1 else 0) := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ i : Fin k, (if m i ∈ S then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm]
    _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = k := by simp

private lemma wheel_count_pair_le_Icc (x : ℤ → ℕ) {a b c₁ c₂ : ℤ}
    (h1 : a ≤ c₁ ∧ c₁ ≤ b) (h2 : a ≤ c₂ ∧ c₂ ≤ b) (hne : c₁ ≠ c₂) :
    x c₁ + x c₂ ≤ ∑ c ∈ Finset.Icc a b, x c := by
  calc x c₁ + x c₂ = ∑ c ∈ ({c₁, c₂} : Finset ℤ), x c := (Finset.sum_pair hne).symm
    _ ≤ ∑ c ∈ Finset.Icc a b, x c := Finset.sum_le_sum_of_subset fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact Finset.mem_Icc.mpr h1
        · rw [Finset.mem_singleton.mp hc]
          exact Finset.mem_Icc.mpr h2

private noncomputable def wheelSpokeShift {k : ℕ} (C : (wheelGraph k).EdgeLabeling ℕ) (c₀ : ℕ)
    (i : Fin k) : ℤ := (C.get none (some i) (wheelGraph_adj_none_some k i) : ℤ) - (c₀ : ℤ)

private noncomputable def wheelRimShift {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (C : (wheelGraph k).EdgeLabeling ℕ) (c₀ : ℕ) (i : Fin k) : ℤ :=
  (C.get (some i) (some (i + 1)) (wheelGraph_adj_succ hk i) : ℤ) - (c₀ : ℤ)

private noncomputable def wheelMinShift {k : ℕ} (C : (wheelGraph k).EdgeLabeling ℕ) (c₀ : ℕ)
    (i : Fin k) : ℤ := (C.minIncidentColor (some i) : ℤ) - (c₀ : ℤ)

private lemma wheel_hrim_spec {k : ℕ} [NeZero k] (hk : 3 ≤ k) {t : ℕ}
    {C : (wheelGraph k).EdgeLabeling ℕ} (hC : (wheelGraph k).IsIntervalEdgeColoring t C)
    (hdeg_some : ∀ i : Fin k, (wheelGraph k).degree (some i) = 3)
    (hiso_some : ∀ i : Fin k, ¬ (wheelGraph k).IsIsolated (some i)) (c₀ : ℕ) (i : Fin k) :
    (wheelRimShift hk C c₀ (i - 1) ≠ wheelSpokeShift C c₀ i ∧
      wheelSpokeShift C c₀ i ≠ wheelRimShift hk C c₀ i ∧
      wheelRimShift hk C c₀ (i - 1) ≠ wheelRimShift hk C c₀ i) ∧
    ∀ z : ℤ, (z = wheelRimShift hk C c₀ (i - 1) ∨ z = wheelSpokeShift C c₀ i ∨
        z = wheelRimShift hk C c₀ i) ↔
      (z = wheelMinShift C c₀ i ∨ z = wheelMinShift C c₀ i + 1 ∨
        z = wheelMinShift C c₀ i + 2) := by
  have hadj_rm := wheelGraph_adj_pred hk i; have hadj_rp := wheelGraph_adj_succ hk i
  have hadj_sp := wheelGraph_adj_some_none k i
  have hcomm_rm : C.get (some i) (some (i - 1)) hadj_rm =
      C.get (some (i - 1)) (some ((i - 1) + 1)) (wheelGraph_adj_succ hk (i - 1)) := by
    rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]; congr 1; ext1
    change s(some i, some (i - 1)) = s(some (i - 1), some ((i - 1) + 1))
    rw [sub_add_cancel, Sym2.eq_swap]
  have hcomm_sp : C.get (some i) none hadj_sp =
      C.get none (some i) (wheelGraph_adj_none_some k i) :=
    @EdgeLabeling.get_comm _ _ _ C _ _ hadj_sp
  have hne : i - 1 ≠ i + 1 := fun h' ↦ not_succ_and_pred_fin hk ⟨h', (sub_add_cancel i 1).symm⟩
  have huniq : ∀ {w₁ w₂} (hw₁ : (wheelGraph k).Adj (some i) w₁)
      (hw₂ : (wheelGraph k).Adj (some i) w₂),
      C.get (some i) w₁ hw₁ = C.get (some i) w₂ hw₂ → w₁ = w₂ := fun hw₁ hw₂ hc ↦
    isProperEdgeColoring_iff_forall_adj.mp hC.isProperEdgeColoring (some i) _ _ hw₁ hw₂
      (by simpa [EdgeLabeling.get_eq] using hc)
  have hne1 : wheelRimShift hk C c₀ (i - 1) ≠ wheelSpokeShift C c₀ i := fun heq ↦
    absurd (huniq hadj_rm hadj_sp (by
      dsimp only [wheelRimShift, wheelSpokeShift] at heq; rw [hcomm_rm, hcomm_sp]; omega)) (by simp)
  have hne2 : wheelSpokeShift C c₀ i ≠ wheelRimShift hk C c₀ i := fun heq ↦
    absurd (huniq hadj_sp hadj_rp (by
      dsimp only [wheelRimShift, wheelSpokeShift] at heq; rw [hcomm_sp]; omega)) (by simp)
  have hne3 : wheelRimShift hk C c₀ (i - 1) ≠ wheelRimShift hk C c₀ i := fun heq ↦
    hne (Option.some.inj (huniq hadj_rm hadj_rp (by
      dsimp only [wheelRimShift] at heq; rw [hcomm_rm]; omega)))
  refine ⟨⟨hne1, hne2, hne3⟩, fun z ↦ ?_⟩
  have hicc := hC.incidentColorSet_eq_Icc (hiso_some i)
  have hspan := hC.maxIncidentColor_add_one_eq (hiso_some i); rw [hdeg_some i] at hspan
  have him_iff : ∀ c : ℕ, c ∈ C.incidentColorSet (some i) ↔
      C.minIncidentColor (some i) ≤ c ∧ c ≤ C.minIncidentColor (some i) + 2 := fun c ↦ by
    rw [hicc, Set.mem_Icc]; omega
  constructor
  · rintro (rfl | rfl | rfl)
    · have hmem := (him_iff _).mp (C.mem_incidentColorSet_of_adj hadj_rm)
      rw [hcomm_rm] at hmem; dsimp only [wheelRimShift, wheelMinShift]; omega
    · have hmem := (him_iff _).mp (C.mem_incidentColorSet_of_adj hadj_sp)
      rw [hcomm_sp] at hmem; dsimp only [wheelSpokeShift, wheelMinShift]; omega
    · have hmem := (him_iff _).mp (C.mem_incidentColorSet_of_adj hadj_rp)
      dsimp only [wheelRimShift, wheelMinShift]; omega
  · intro hz
    have hmz : C.minIncidentColor (some i) ≤ (z + (c₀ : ℤ)).toNat ∧
        (z + (c₀ : ℤ)).toNat ≤ C.minIncidentColor (some i) + 2 := by
      dsimp only [wheelMinShift] at hz; omega
    have hz_nonneg : 0 ≤ z + (c₀ : ℤ) := by dsimp only [wheelMinShift] at hz; omega
    obtain ⟨w, hw, hweq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ((him_iff _).mpr hmz)
    rcases wheelGraph_neighbor_mem hk i w hw with rfl | rfl | rfl
    · right; left; rw [hcomm_sp] at hweq; dsimp only [wheelSpokeShift]; omega
    · left; rw [hcomm_rm] at hweq; dsimp only [wheelRimShift]; omega
    · right; right; dsimp only [wheelRimShift]; omega

private lemma wheel_hx_count {k : ℕ} [NeZero k] (h r m : Fin k → ℤ)
    (hh_range : ∀ i : Fin k, 0 ≤ h i ∧ h i < (k : ℤ)) (hh_inj : Function.Injective h)
    (hh_surj : ∀ c : ℤ, 0 ≤ c → c < (k : ℤ) → ∃ i : Fin k, h i = c)
    (hrim_spec : ∀ i : Fin k, (r (i - 1) ≠ h i ∧ h i ≠ r i ∧ r (i - 1) ≠ r i) ∧
      ∀ z : ℤ, (z = r (i - 1) ∨ z = h i ∨ z = r i) ↔ (z = m i ∨ z = m i + 1 ∨ z = m i + 2))
    (c : ℤ) :
    (Finset.univ.filter fun i : Fin k ↦ m i = c - 2).card +
      (Finset.univ.filter fun i : Fin k ↦ m i = c - 1).card +
      (Finset.univ.filter fun i : Fin k ↦ m i = c).card =
    (if 0 ≤ c ∧ c < (k : ℤ) then 1 else 0) +
      2 * (Finset.univ.filter fun i : Fin k ↦ r i = c).card := by
  have hpt : ∀ i : Fin k, (if m i = c - 2 then 1 else 0) + (if m i = c - 1 then 1 else 0) +
        (if m i = c then 1 else 0) =
      (if r (i - 1) = c then 1 else 0) + (if h i = c then 1 else 0) +
        (if r i = c then 1 else 0) := fun i ↦ by
    obtain ⟨⟨hne1, hne2, hne3⟩, hiff⟩ := hrim_spec i
    have lhs1 : (if m i = c - 2 then 1 else 0) + (if m i = c - 1 then 1 else 0) +
        (if m i = c then 1 else 0) = if c = m i ∨ c = m i + 1 ∨ c = m i + 2 then 1 else 0 := by
      by_cases a : m i = c - 2 <;> by_cases b : m i = c - 1 <;> by_cases d : m i = c <;>
        simp [a, b, d] <;> omega
    have rhs1 : (if r (i - 1) = c then 1 else 0) + (if h i = c then 1 else 0) +
        (if r i = c then 1 else 0) = if r (i - 1) = c ∨ h i = c ∨ r i = c then 1 else 0 := by
      by_cases h1 : r (i - 1) = c <;> by_cases h2 : h i = c <;> by_cases h3 : r i = c <;>
        simp only [h1, h2, h3, ↓reduceIte, or_true, or_false, add_zero, zero_add]
      · exact False.elim (hne1 (h1.trans h2.symm))
      · exact False.elim (hne1 (h1.trans h2.symm))
      · exact False.elim (hne3 (h1.trans h3.symm))
      · exact False.elim (hne2 (h2.trans h3.symm))
    rw [lhs1, rhs1]; refine if_congr ?_ rfl rfl
    have hc := hiff c; constructor <;> intro hz
    · rcases hc.mpr hz with h' | h' | h' <;> omega
    · rcases hc.mp (by omega) with h' | h' | h' <;> omega
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = _) fun i _ ↦ hpt i
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  have hu_shift : (Finset.univ.filter fun i : Fin k ↦ r (i - 1) = c).card =
      (Finset.univ.filter fun i : Fin k ↦ r i = c).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.subRight (1 : Fin k)) _ _ (fun _ ↦ rfl)
  have hh_count : (Finset.univ.filter fun i : Fin k ↦ h i = c).card =
      if 0 ≤ c ∧ c < (k : ℤ) then 1 else 0 := by
    split_ifs with hc
    · obtain ⟨i₀, hi₀⟩ := hh_surj c hc.1 hc.2
      have hsing : Finset.univ.filter (fun i : Fin k ↦ h i = c) = {i₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hi ↦ hh_inj (hi.trans hi₀.symm), fun hi ↦ hi ▸ hi₀⟩
      rw [hsing, Finset.card_singleton]
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by
        have := hh_range i; omega)
  rw [hu_shift, hh_count] at hsum; omega

private lemma wheel_q_ge_four_contradiction {k q : ℕ} [NeZero k] (hk : 3 ≤ k) (hq4 : 4 ≤ q)
    (hkq : k = 3 * q) (m : Fin k → ℤ)
    (hm_step : ∀ i : Fin k, m (i + 1) - m i ≤ 2 ∧ m i - m (i + 1) ≤ 2)
    (hx_mid : ∀ n : ℕ, n < k →
      (Finset.univ.filter fun i : Fin k ↦ m i = (n : ℤ)).card % 2 = if n % 3 = 0 then 1 else 0)
    {SL SR : Finset ℤ}
    (hSL_ub : ∀ c ∈ SL, c ≤ 1) (hSR_lb : ∀ c ∈ SR, ((3 * q - 4 : ℕ) : ℤ) ≤ c)
    (hSL : 3 ≤ ∑ c ∈ SL, (Finset.univ.filter fun i : Fin k ↦ m i = c).card)
    (hSR : 3 ≤ ∑ c ∈ SR, (Finset.univ.filter fun i : Fin k ↦ m i = c).card) : False := by
  let x : ℤ → ℕ := fun c ↦ (Finset.univ.filter fun i : Fin k ↦ m i = c).card
  change ∀ n < k, x (n : ℤ) % 2 = if n % 3 = 0 then 1 else 0 at hx_mid
  change 3 ≤ ∑ c ∈ SL, x c at hSL; change 3 ≤ ∑ c ∈ SR, x c at hSR
  have hx0_pos : 1 ≤ x 0 := by have := hx_mid 0 (by omega); norm_num at this; omega
  have hx3q3_pos : 1 ≤ x ((3 * q - 3 : ℕ) : ℤ) := by
    have := hx_mid (3 * q - 3) (by omega)
    rw [ite_eq_left (by omega : (3 * q - 3) % 3 = 0)] at this; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hx0_pos : 0 < x 0)
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (hx3q3_pos : 0 < x ((3 * q - 3 : ℕ) : ℤ))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hi₁
  have hi₀₁ : i₀ ≠ i₁ := fun h' ↦ by rw [h'] at hi₀; omega
  let d₁ : ℕ := (i₁ - i₀).val; let d₂ : ℕ := (i₀ - i₁).val
  have hd₁_pos : 0 < d₁ :=
    Nat.pos_iff_ne_zero.mpr fun h0 ↦ hi₀₁ (eq_of_sub_eq_zero (Fin.ext h0)).symm
  have hd₂_pos : 0 < d₂ := Nat.pos_iff_ne_zero.mpr fun h0 ↦ hi₀₁ (eq_of_sub_eq_zero (Fin.ext h0))
  have hd₁_lt : d₁ < k := (i₁ - i₀).isLt; have hd₂_lt : d₂ < k := (i₀ - i₁).isLt
  have hd₁₂ : d₁ + d₂ = k := by
    have hv := congrArg Fin.val (by abel : (i₁ - i₀) + (i₀ - i₁) = 0)
    rw [Fin.val_add, Fin.val_zero] at hv
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (hv : (d₁ + d₂) % k = 0)
    rcases c with _ | _ | c
    · rw [mul_zero] at hc; omega
    · simpa using hc
    · have hk2 : 2 * k ≤ k * (c + 1 + 1) := by
        calc 2 * k = k * 2 := Nat.mul_comm 2 k
          _ ≤ k * (c + 1 + 1) := Nat.mul_le_mul_left k (by omega)
      omega
  have hofNat0 : Fin.ofNat k 0 = 0 := Fin.ext (by rw [Fin.val_ofNat, Nat.zero_mod, Fin.val_zero])
  have hofNatS : ∀ t : ℕ, Fin.ofNat k (t + 1) = Fin.ofNat k t + 1 := fun t ↦ Fin.ext (by
    rw [Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, fin_val_one hk, Nat.mod_add_mod])
  let f₁ : ℕ → Fin k := fun t ↦ i₀ + Fin.ofNat k t
  let f₂ : ℕ → Fin k := fun t ↦ i₁ + Fin.ofNat k t
  have hf₁_0 : f₁ 0 = i₀ := by dsimp only [f₁]; rw [hofNat0, add_zero]
  have hf₁_d : f₁ d₁ = i₁ := by dsimp only [f₁, d₁]; rw [Fin.ofNat_val_eq_self]; abel
  have hf₂_0 : f₂ 0 = i₁ := by dsimp only [f₂]; rw [hofNat0, add_zero]
  have hf₂_d : f₂ d₂ = i₀ := by dsimp only [f₂, d₂]; rw [Fin.ofNat_val_eq_self]; abel
  have hf₁_step : ∀ t, m (f₁ (t + 1)) - m (f₁ t) ≤ 2 := fun t ↦ by
    have hsucc : f₁ (t + 1) = f₁ t + 1 := by dsimp only [f₁]; rw [hofNatS, add_assoc]
    rw [hsucc]; exact (hm_step (f₁ t)).1
  have hf₂_step : ∀ t < d₂, m (f₂ (d₂ - (t + 1))) - m (f₂ (d₂ - t)) ≤ 2 := fun t ht ↦ by
    have hsucc : f₂ (d₂ - t) = f₂ (d₂ - (t + 1)) + 1 := by
      have h : d₂ - t = (d₂ - (t + 1)) + 1 := by omega
      dsimp only [f₂]; rw [h, hofNatS, add_assoc]
    rw [hsucc]; exact (hm_step (f₂ (d₂ - (t + 1)))).2
  have hf_disj : ∀ t₁ < d₁, ∀ t₂ < d₂, 0 < t₁ → 0 < t₂ → f₁ t₁ ≠ f₂ t₂ := by
    intro t₁ ht₁ t₂ ht₂ ht₁0 ht₂0 heq
    have hsub1 : (f₁ t₁ - i₀).val = t₁ := by
      dsimp only [f₁]; rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (f₂ t₂ - i₀).val = d₁ + t₂ := by
      have h2 : f₂ t₂ - i₀ = (i₁ - i₀) + Fin.ofNat k t₂ := by dsimp only [f₂]; abel
      rw [h2, Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : t₂ < k),
        Nat.mod_eq_of_lt (by omega : d₁ + t₂ < k)]
    have := congrArg (fun v ↦ (v - i₀).val) heq; omega
  have h_avoid_both : ∀ c : ℤ, 0 < c → c < ((3 * q - 3 : ℕ) : ℤ) → x c = 1 →
      (∃ i : Fin k, m i = c - 1) ∧ (∃ i : Fin k, m i = c + 1) := by
    intro c hc0 hck hxc
    obtain ⟨vc, hvc⟩ := Finset.card_eq_one.mp hxc
    have hvc_mem : vc ∈ Finset.univ.filter fun i : Fin k ↦ m i = c := by
      rw [hvc]; exact Finset.mem_singleton_self vc
    have hmvc : m vc = c := (Finset.mem_filter.mp hvc_mem).2
    have hvc_ne0 : vc ≠ i₀ := fun h' ↦ by rw [h', hi₀] at hmvc; omega
    have hvc_ne1 : vc ≠ i₁ := fun h' ↦ by rw [h', hi₁] at hmvc; omega
    have huniq : ∀ i : Fin k, m i = c → i = vc := fun i hi ↦
      Finset.mem_singleton.mp (hvc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    by_cases hex1 : ∃ t₁, 0 < t₁ ∧ t₁ < d₁ ∧ f₁ t₁ = vc
    · obtain ⟨t₁, ht₁0, ht₁d, ht₁eq⟩ := hex1
      have havoid2 : ∀ t ≤ d₂, m (f₂ (d₂ - t)) ≠ c := fun t ht hmt ↦ by
        have heq := huniq _ hmt
        by_cases ht0 : t = 0
        · subst ht0; simp [hf₂_d] at heq; exact hvc_ne0 heq.symm
        · by_cases htd : t = d₂
          · subst htd; simp [hf₂_0] at heq; exact hvc_ne1 heq.symm
          · exact hf_disj t₁ ht₁d (d₂ - t) (by omega) ht₁0 (by omega) (ht₁eq.trans heq.symm)
      obtain ⟨⟨_, _, htL⟩, ⟨_, _, htR⟩⟩ := arc_avoids_hits_neighbors (L := d₂)
        (g := fun t ↦ m (f₂ (d₂ - t))) hf₂_step (by rw [Nat.sub_zero, hf₂_d, hi₀]; exact hc0)
        (by rw [Nat.sub_self, hf₂_0, hi₁]; exact hck) havoid2
      exact ⟨⟨_, htL⟩, ⟨_, htR⟩⟩
    · have havoid1 : ∀ t ≤ d₁, m (f₁ t) ≠ c := fun t ht hmt ↦ by
        have heq := huniq _ hmt
        by_cases ht0 : t = 0
        · subst ht0; rw [hf₁_0] at heq; exact hvc_ne0 heq.symm
        · by_cases htd : t = d₁
          · subst htd; rw [hf₁_d] at heq; exact hvc_ne1 heq.symm
          · exact hex1 ⟨t, by omega, by omega, heq⟩
      obtain ⟨⟨_, _, htL⟩, ⟨_, _, htR⟩⟩ := arc_avoids_hits_neighbors (L := d₁)
        (g := fun t ↦ m (f₁ t)) (fun t _ ↦ hf₁_step t) (by rw [hf₁_0, hi₀]; exact hc0)
        (by rw [hf₁_d, hi₁]; exact hck) havoid1
      exact ⟨⟨_, htL⟩, ⟨_, htR⟩⟩
  have hx23 : 3 ≤ x 2 + x 3 := by
    have hx3p := hx_mid 3 (by omega); norm_num at hx3p
    by_cases hx3_eq1 : x 3 = 1
    · obtain ⟨⟨i2, hi2⟩, -⟩ := h_avoid_both 3 (by omega) (by omega) hx3_eq1
      have hx2_pos : 1 ≤ x 2 := Nat.succ_le_of_lt
        (Finset.card_pos.mpr ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_univ i2, hi2⟩⟩)
      have hx2p := hx_mid 2 (by omega); norm_num at hx2p; omega
    · omega
  have hxSQ2 : 3 ≤ x ((3 * q - 6 : ℕ) : ℤ) + x ((3 * q - 5 : ℕ) : ℤ) := by
    have hxq2p := hx_mid (3 * q - 6) (by omega)
    rw [ite_eq_left (by omega : (3 * q - 6) % 3 = 0)] at hxq2p
    by_cases hxq2_eq1 : x ((3 * q - 6 : ℕ) : ℤ) = 1
    · obtain ⟨-, ⟨i5, hi5⟩⟩ := h_avoid_both ((3 * q - 6 : ℕ) : ℤ) (by omega) (by omega) hxq2_eq1
      have hx5_pos : 1 ≤ x ((3 * q - 5 : ℕ) : ℤ) := Nat.succ_le_of_lt (Finset.card_pos.mpr
        ⟨i5, Finset.mem_filter.mpr ⟨Finset.mem_univ i5, by omega⟩⟩)
      have hxp := hx_mid (3 * q - 5) (by omega)
      rw [ite_eq_right (by omega : (3 * q - 5) % 3 ≠ 0)] at hxp; omega
    · omega
  have hgap : ∀ j ∈ Finset.Ico 1 (q - 2),
      2 ≤ x ((3 * j + 1 : ℕ) : ℤ) + x ((3 * j + 2 : ℕ) : ℤ) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    obtain ⟨t₁, ht₁0, ht₁d, ht₁⟩ := arc_hits_pair (g := fun t ↦ m (f₁ t)) (L := d₁)
      (a := (3 * j + 1 : ℕ)) (fun t _ ↦ hf₁_step t)
      (by rw [hf₁_0, hi₀]; omega) (by rw [hf₁_d, hi₁]; omega)
    obtain ⟨t₂, ht₂0, ht₂d, ht₂⟩ := arc_hits_pair (g := fun t ↦ m (f₂ (d₂ - t))) (L := d₂)
      (a := (3 * j + 1 : ℕ)) hf₂_step
      (by rw [Nat.sub_zero, hf₂_d, hi₀]; omega) (by rw [Nat.sub_self, hf₂_0, hi₁]; omega)
    have hpair : ({f₁ t₁, f₂ (d₂ - t₂)} : Finset (Fin k)) ⊆
        (Finset.univ.filter fun i ↦ m i = ((3 * j + 1 : ℕ) : ℤ)) ∪
        (Finset.univ.filter fun i ↦ m i = ((3 * j + 2 : ℕ) : ℤ)) := fun v hv ↦ by
      rw [Finset.mem_union]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rcases ht₁ with h | h <;> [left; right] <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · rw [Finset.mem_singleton.mp hv]; rcases ht₂ with h | h <;> [left; right] <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard2 : ({f₁ t₁, f₂ (d₂ - t₂)} : Finset (Fin k)).card = 2 :=
      Finset.card_pair (hf_disj t₁ ht₁d (d₂ - t₂) (by omega) ht₁0 (by omega))
    calc 2 = ({f₁ t₁, f₂ (d₂ - t₂)} : Finset (Fin k)).card := hcard2.symm
      _ ≤ ((Finset.univ.filter fun i ↦ m i = ((3 * j + 1 : ℕ) : ℤ)) ∪
          (Finset.univ.filter fun i ↦ m i = ((3 * j + 2 : ℕ) : ℤ))).card :=
        Finset.card_le_card hpair
      _ ≤ x ((3 * j + 1 : ℕ) : ℤ) + x ((3 * j + 2 : ℕ) : ℤ) :=
        Finset.card_union_le _ _
  have hmult : ∀ j ∈ Finset.Ico 2 (q - 2), 1 ≤ x ((3 * j : ℕ) : ℤ) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; have hp := hx_mid (3 * j) (by omega)
    rw [ite_eq_left (by omega : (3 * j) % 3 = 0)] at hp; omega
  have hmid_ge : 2 * (q - 3) + (q - 4) ≤ ∑ c ∈ Finset.Ico 4 (3 * q - 6), x (c : ℤ) := by
    have hsum_eq := wheel_sum_Ico_mod3 x (n := q - 3) (by omega)
    rw [show 3 * (q - 3) + 3 = 3 * q - 6 by omega, show q - 3 + 1 = q - 2 by omega] at hsum_eq
    have hsum1 : 2 * (q - 3) ≤
        ∑ j ∈ Finset.Ico 1 (q - 2), (x ((3 * j + 1 : ℕ) : ℤ) + x ((3 * j + 2 : ℕ) : ℤ)) :=
      (by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]; omega :
        2 * (q - 3) ≤ ∑ _j ∈ Finset.Ico 1 (q - 2), 2).trans (Finset.sum_le_sum hgap)
    have hsum2 : q - 4 ≤ ∑ j ∈ Finset.Ico 2 (q - 2), x ((3 * j : ℕ) : ℤ) :=
      (by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega :
        q - 4 ≤ ∑ _j ∈ Finset.Ico 2 (q - 2), 1).trans (Finset.sum_le_sum hmult)
    rw [hsum_eq]; exact add_le_add hsum1 hsum2
  let SM : Finset ℤ := (Finset.Ico 2 (3 * q - 4)).image Nat.cast
  have hSM : 6 + (2 * (q - 3) + (q - 4)) ≤ ∑ c ∈ SM, x c := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Int.natCast_inj.mp h)]
    have hsplit1 := (Finset.sum_Ico_consecutive (fun c ↦ x (c : ℤ))
      (by omega : 2 ≤ 4) (by omega : 4 ≤ 3 * q - 4)).symm
    have hsplit2 := (Finset.sum_Ico_consecutive (fun c ↦ x (c : ℤ))
      (by omega : 4 ≤ 3 * q - 6) (by omega : 3 * q - 6 ≤ 3 * q - 4)).symm
    have h24 : ∑ c ∈ Finset.Ico (2 : ℕ) 4, x (c : ℤ) = x 2 + x 3 := by
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ 3),
        Finset.sum_Ico_succ_top (by omega : 2 ≤ 2), Finset.Ico_self, Finset.sum_empty, zero_add]
      rfl
    have hq64 : ∑ c ∈ Finset.Ico (3 * q - 6) (3 * q - 4), x (c : ℤ) =
        x ((3 * q - 6 : ℕ) : ℤ) + x ((3 * q - 5 : ℕ) : ℤ) := by
      rw [show 3 * q - 4 = (3 * q - 5) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 3 * q - 6 ≤ 3 * q - 5),
        show 3 * q - 5 = (3 * q - 6) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 3 * q - 6 ≤ 3 * q - 6),
        Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [hsplit1, hsplit2, h24, hq64]
    omega
  have hdLM : Disjoint SL SM := Finset.disjoint_left.mpr fun c hcL hcM ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hcM
    have := hSL_ub _ hcL; have := (Finset.mem_Ico.mp hn).1; omega
  have hdLMR : Disjoint (SL ∪ SM) SR := Finset.disjoint_left.mpr fun c hcLM hcR ↦ by
    have hcR1 := hSR_lb c hcR
    rcases Finset.mem_union.mp hcLM with hcL | hcM
    · have := hSL_ub _ hcL; omega
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hcM; have := (Finset.mem_Ico.mp hn).2; omega
  have htotal := wheel_sum_countVal_le m (SL ∪ SM ∪ SR)
  change ∑ c ∈ SL ∪ SM ∪ SR, x c ≤ k at htotal
  rw [Finset.sum_union hdLMR, Finset.sum_union hdLM] at htotal
  have h3q : 3 + (6 + (2 * (q - 3) + (q - 4))) + 3 ≤ k :=
    (add_le_add (add_le_add hSL hSM) hSR).trans htotal
  omega

private lemma wheelGraph_intervalColorable_only_3_6_9 {k : ℕ} (hk : 3 ≤ k)
    (hcol : (wheelGraph k).IsIntervalColorable) : k = 3 ∨ k = 6 ∨ k = 9 := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨t, ht, C, hC⟩ := hcol
  have hdeg_none : (wheelGraph k).degree none = k := by
    have hnb : (wheelGraph k).neighborFinset none = Finset.univ.image some := by
      ext w; rcases w with _ | i <;> simp [wheelGraph_adj_none_some]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_image_of_injective _
      (Option.some_injective _), Finset.card_univ, Fintype.card_fin]
  have hdeg_some : ∀ i : Fin k, (wheelGraph k).degree (some i) = 3 := fun i ↦ by
    have hnb : (wheelGraph k).neighborFinset (some i) = {none, some (i - 1), some (i + 1)} := by
      ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨wheelGraph_neighbor_mem hk i w, ?_⟩
      rintro (rfl | rfl | rfl) <;>
        [exact wheelGraph_adj_some_none k i; exact wheelGraph_adj_pred hk i;
          exact wheelGraph_adj_succ hk i]
    have hne : i - 1 ≠ i + 1 := fun h' ↦ not_succ_and_pred_fin hk ⟨h', (sub_add_cancel i 1).symm⟩
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp [hne])]
  have hiso_none : ¬ (wheelGraph k).IsIsolated none := not_isIsolated_wheelGraph (by omega) none
  have hiso_some : ∀ i : Fin k, ¬ (wheelGraph k).IsIsolated (some i) :=
    fun i ↦ not_isIsolated_wheelGraph (by omega) (some i)
  let c₀ : ℕ := C.minIncidentColor none
  have hnone_icc := hC.incidentColorSet_eq_Icc hiso_none
  have hnone_span := hC.maxIncidentColor_add_one_eq hiso_none; rw [hdeg_none] at hnone_span
  have hnone_iff : ∀ c : ℕ, c ∈ C.incidentColorSet none ↔ c₀ ≤ c ∧ c < c₀ + k := fun c ↦ by
    rw [hnone_icc, Set.mem_Icc]
    change (c₀ ≤ c ∧ c ≤ C.maxIncidentColor none) ↔ c₀ ≤ c ∧ c < c₀ + k; omega
  let h := wheelSpokeShift C c₀; let r := wheelRimShift hk C c₀; let m := wheelMinShift C c₀
  have hh_range : ∀ i : Fin k, 0 ≤ h i ∧ h i < (k : ℤ) := fun i ↦ by
    have hmem := (hnone_iff _).mp (C.mem_incidentColorSet_of_adj (wheelGraph_adj_none_some k i))
    dsimp only [h, wheelSpokeShift]; omega
  have hh_inj : Function.Injective h := fun i₁ i₂ heq ↦ by
    have hc : C.get none (some i₁) (wheelGraph_adj_none_some k i₁) =
        C.get none (some i₂) (wheelGraph_adj_none_some k i₂) := by
      dsimp only [h, wheelSpokeShift] at heq; omega
    exact Option.some.inj (isProperEdgeColoring_iff_forall_adj.mp hC.isProperEdgeColoring
      none (some i₁) (some i₂) (wheelGraph_adj_none_some k i₁) (wheelGraph_adj_none_some k i₂)
      (by simpa [EdgeLabeling.get_eq] using hc))
  have hh_surj : ∀ c : ℤ, 0 ≤ c → c < (k : ℤ) → ∃ i : Fin k, h i = c := fun c hc0 hck ↦ by
    obtain ⟨_ | i, hw, hweq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
      ((hnone_iff (c₀ + c.toNat)).mpr ⟨by omega, by omega⟩)
    · exact False.elim hw
    · refine ⟨i, ?_⟩; dsimp only [h, wheelSpokeShift]; rw [hweq]; omega
  have hrim_spec : ∀ i : Fin k, (r (i - 1) ≠ h i ∧ h i ≠ r i ∧ r (i - 1) ≠ r i) ∧
      ∀ z : ℤ, (z = r (i - 1) ∨ z = h i ∨ z = r i) ↔ (z = m i ∨ z = m i + 1 ∨ z = m i + 2) :=
    fun i ↦ wheel_hrim_spec hk hC hdeg_some hiso_some c₀ i
  have hm_step : ∀ i : Fin k, m (i + 1) - m i ≤ 2 ∧ m i - m (i + 1) ≤ 2 := fun i ↦ by
    have h1 := ((hrim_spec i).2 (r i)).mp (Or.inr (Or.inr rfl))
    have h2 := ((hrim_spec (i + 1)).2 (r i)).mp (Or.inl (by simp))
    omega
  let x : ℤ → ℕ := fun c ↦ (Finset.univ.filter fun i : Fin k ↦ m i = c).card
  let u : ℤ → ℕ := fun c ↦ (Finset.univ.filter fun i : Fin k ↦ r i = c).card
  have hx_count : ∀ c : ℤ,
      x (c - 2) + x (c - 1) + x c = (if 0 ≤ c ∧ c < (k : ℤ) then 1 else 0) + 2 * u c :=
    fun c ↦ wheel_hx_count h r m hh_range hh_inj hh_surj hrim_spec c
  let img := (Finset.univ : Finset (Fin k)).image m
  have himg : img.Nonempty := ⟨m ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let A : ℤ := min 0 (img.min' himg); let D : ℤ := max (k : ℤ) (img.max' himg)
  have hx_lo : ∀ c < A, x c = 0 := fun c hc ↦ Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by
      have := Finset.min'_le img _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
      have : A ≤ img.min' himg := min_le_right _ _; omega)
  have hx_hi : ∀ c : ℤ, D < c → x c = 0 := fun c hc ↦ Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by
      have := Finset.le_max' img _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
      have : img.max' himg ≤ D := le_max_right _ _; omega)
  have hx_neg_even := wheel_parity_neg A (min_le_left _ _) hx_lo hx_count
  have hx_mid_parity := wheel_parity_mid hx_count hx_neg_even
  have hx_ge_even := wheel_parity_ge D (le_max_left _ _) hx_hi hx_count
  have hk_dvd : 3 ∣ k := by
    have hm2 := hx_mid_parity (k - 2) (by omega); have hm1 := hx_mid_parity (k - 1) (by omega)
    have he2 := hx_ge_even ((k - 2 : ℕ) : ℤ) (by omega)
    have he1 := hx_ge_even ((k - 1 : ℕ) : ℤ) (by omega)
    exact Nat.dvd_of_mod_eq_zero (by split_ifs at hm2 hm1 <;> omega)
  obtain ⟨q, hkq⟩ := hk_dvd
  by_cases hq4 : q ≤ 3
  · omega
  · have hq_ge : 4 ≤ q := by omega
    have hx0_pos : 1 ≤ x 0 := by have := hx_mid_parity 0 (by omega); norm_num at this; omega
    have hx3q3_pos : 1 ≤ x ((3 * q - 3 : ℕ) : ℤ) := by
      have := hx_mid_parity (3 * q - 3) (by omega)
      rw [ite_eq_left (by omega : (3 * q - 3) % 3 = 0)] at this; omega
    have mem_u : ∀ {c : ℤ} {i : Fin k}, r i = c → 1 ≤ u c := fun hc ↦
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩)
    have hSL : 3 ≤ ∑ c ∈ Finset.Icc A 1, x c := by
      by_cases hneg : ∃ i : Fin k, m i < 0
      · obtain ⟨i, hi⟩ := hneg
        have hc1 : 1 ≤ x (m i) := Nat.succ_le_of_lt
          (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
        have hcev := hx_neg_even (m i) hi
        have hmin : A ≤ m i := (min_le_right _ _).trans
          (Finset.min'_le img _ (Finset.mem_image_of_mem m (Finset.mem_univ i)))
        have hle := wheel_count_pair_le_Icc x (a := A) (b := 1) ⟨hmin, by omega⟩
          ⟨min_le_left _ _, by omega⟩ (by omega : m i ≠ 0)
        omega
      · push Not at hneg
        have hx_n2 : x (-2) = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by have := hneg i; omega)
        have hx_n1 : x (-1) = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by have := hneg i; omega)
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hx0_pos : 0 < x 0)
        have hm0 : m i₀ = 0 := (Finset.mem_filter.mp hi₀).2
        have hu01 : 1 ≤ u 0 ∨ 1 ≤ u 1 := by
          rcases ((hrim_spec i₀).2 0).mpr (Or.inl hm0.symm) with h0 | h0 | h0
          · exact Or.inl (mem_u h0.symm)
          · rcases ((hrim_spec i₀).2 1).mpr (Or.inr (Or.inl (by omega))) with h1 | h1 | h1
            · exact Or.inr (mem_u h1.symm)
            · exact False.elim (one_ne_zero (h1.trans h0.symm))
            · exact Or.inr (mem_u h1.symm)
          · exact Or.inl (mem_u h0.symm)
        have hc0 := hx_count 0; have hc1 := hx_count 1
        rw [ite_eq_left ⟨le_rfl, by omega⟩, show (0 : ℤ) - 2 = -2 by rfl,
          show (0 : ℤ) - 1 = -1 by rfl, hx_n2, hx_n1] at hc0
        rw [ite_eq_left ⟨by omega, by omega⟩, show (1 : ℤ) - 2 = -1 by rfl,
          show (1 : ℤ) - 1 = 0 by rfl, hx_n1] at hc1
        have hle := wheel_count_pair_le_Icc x (a := A) (b := 1) ⟨min_le_left _ _, by omega⟩
          ⟨(min_le_left _ _).trans (by omega), le_rfl⟩ (by omega : (0 : ℤ) ≠ 1)
        rcases hu01 with h0u | h1u <;> omega
    have hSR : 3 ≤ ∑ c ∈ Finset.Icc ((3 * q - 4 : ℕ) : ℤ) D, x c := by
      by_cases hpos : ∃ i : Fin k, ((3 * q - 2 : ℕ) : ℤ) ≤ m i
      · obtain ⟨i, hi⟩ := hpos
        have hc1 : 1 ≤ x (m i) := Nat.succ_le_of_lt
          (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
        have hcev := hx_ge_even (m i) (by omega)
        have hmax : m i ≤ D :=
          (Finset.le_max' img _ (Finset.mem_image_of_mem m (Finset.mem_univ i))).trans
            (le_max_right _ _)
        have hle := wheel_count_pair_le_Icc x (a := ((3 * q - 4 : ℕ) : ℤ)) (b := D)
          ⟨by omega, (by omega : ((3 * q - 3 : ℕ) : ℤ) ≤ k).trans (le_max_left _ _)⟩
          ⟨by omega, hmax⟩ (by omega : ((3 * q - 3 : ℕ) : ℤ) ≠ m i)
        omega
      · push Not at hpos
        have hx_p1 : x ((3 * q - 2 : ℕ) : ℤ) = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by have := hpos i; omega)
        have hx_p2 : x ((3 * q - 1 : ℕ) : ℤ) = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by have := hpos i; omega)
        obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (hx3q3_pos : 0 < x ((3 * q - 3 : ℕ) : ℤ))
        have hm3 : m i₁ = ((3 * q - 3 : ℕ) : ℤ) := (Finset.mem_filter.mp hi₁).2
        have huR : 1 ≤ u ((3 * q - 2 : ℕ) : ℤ) ∨ 1 ≤ u ((3 * q - 1 : ℕ) : ℤ) := by
          rcases ((hrim_spec i₁).2 ((3 * q - 2 : ℕ) : ℤ)).mpr
              (Or.inr (Or.inl (by omega))) with h2 | h2 | h2
          · exact Or.inl (mem_u h2.symm)
          · rcases ((hrim_spec i₁).2 ((3 * q - 1 : ℕ) : ℤ)).mpr
                (Or.inr (Or.inr (by omega))) with h1 | h1 | h1
            · exact Or.inr (mem_u h1.symm)
            · exact False.elim (by omega)
            · exact Or.inr (mem_u h1.symm)
          · exact Or.inl (mem_u h2.symm)
        have hc2 := hx_count ((3 * q - 2 : ℕ) : ℤ); have hc1 := hx_count ((3 * q - 1 : ℕ) : ℤ)
        rw [ite_eq_left ⟨by omega, by omega⟩,
          show ((3 * q - 2 : ℕ) : ℤ) - 2 = ((3 * q - 4 : ℕ) : ℤ) by omega,
          show ((3 * q - 2 : ℕ) : ℤ) - 1 = ((3 * q - 3 : ℕ) : ℤ) by omega, hx_p1] at hc2
        rw [ite_eq_left ⟨by omega, by omega⟩,
          show ((3 * q - 1 : ℕ) : ℤ) - 2 = ((3 * q - 3 : ℕ) : ℤ) by omega,
          show ((3 * q - 1 : ℕ) : ℤ) - 1 = ((3 * q - 2 : ℕ) : ℤ) by omega, hx_p1, hx_p2] at hc1
        have hle := wheel_count_pair_le_Icc x (a := ((3 * q - 4 : ℕ) : ℤ)) (b := D)
          ⟨le_rfl, (by omega : ((3 * q - 4 : ℕ) : ℤ) ≤ k).trans (le_max_left _ _)⟩
          ⟨by omega, (by omega : ((3 * q - 3 : ℕ) : ℤ) ≤ k).trans (le_max_left _ _)⟩
          (by omega : ((3 * q - 4 : ℕ) : ℤ) ≠ ((3 * q - 3 : ℕ) : ℤ))
        rcases huR with h2u | h1u <;> omega
    exact False.elim (wheel_q_ge_four_contradiction hk hq_ge hkq m hm_step hx_mid_parity
      (fun c hc ↦ (Finset.mem_Icc.mp hc).2) (fun c hc ↦ (Finset.mem_Icc.mp hc).1) hSL hSR)

/-- **Casselgren--Petrosyan wheel classification (2021).** For every `k ≥ 3`, the wheel graph
`wheelGraph k` (`W_k` on `k + 1` vertices) is interval colorable if and only if
`k = 3 ∨ k = 6 ∨ k = 9`. -/
theorem isIntervalColorable_wheelGraph_iff {k : ℕ} (hk : 3 ≤ k) :
    (wheelGraph k).IsIntervalColorable ↔ k = 3 ∨ k = 6 ∨ k = 9 := by
  refine ⟨wheelGraph_intervalColorable_only_3_6_9 hk, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact isIntervalColorable_wheelGraph_three
  · exact isIntervalColorable_wheelGraph_six
  · exact isIntervalColorable_wheelGraph_nine

/-- For every `k ≥ 3`, `wheelGraph k` has interval coloring impropriety `1` if and only if
`k = 3 ∨ k = 6 ∨ k = 9`. -/
theorem intervalColoringImpropriety_wheelGraph_eq_one_iff {k : ℕ} (hk : 3 ≤ k) :
    (wheelGraph k).intervalColoringImpropriety = 1 ↔ k = 3 ∨ k = 6 ∨ k = 9 :=
  intervalColoringImpropriety_eq_one_iff.trans (isIntervalColorable_wheelGraph_iff hk)

/-- For every `k ≥ 3` with `k ≠ 3`, `k ≠ 6`, and `k ≠ 9`, the wheel graph `wheelGraph k` has
interval coloring impropriety `2`. -/
theorem intervalColoringImpropriety_wheelGraph_eq_two {k : ℕ} (hk : 3 ≤ k)
    (h3 : k ≠ 3) (h6 : k ≠ 6) (h9 : k ≠ 9) :
    (wheelGraph k).intervalColoringImpropriety = 2 := by
  have hne_bot : wheelGraph k ≠ ⊥ := fun hbot ↦ by
    have hadj : (wheelGraph k).Adj none (some ⟨0, by omega⟩) := wheelGraph_adj_none_some k _
    rw [hbot] at hadj; exact hadj
  have hge1 : 1 ≤ (wheelGraph k).intervalColoringImpropriety :=
    one_le_intervalColoringImpropriety_iff.mpr hne_bot
  have hne1 : (wheelGraph k).intervalColoringImpropriety ≠ 1 := fun h ↦
    ((intervalColoringImpropriety_wheelGraph_eq_one_iff hk).mp h).elim h3 (fun h' ↦ h'.elim h6 h9)
  have hle2 : (wheelGraph k).intervalColoringImpropriety ≤ 2 :=
    intervalColoringImpropriety_wheelGraph_le_two hk
  omega

end WheelGraphs

/-! ### Canonical open conjectures on `2`-improper interval colorability -/

section OpenConjectures

/-- **Casselgren--Petrosyan Complete Multipartite Improper Interval Coloring Conjecture**
(C. J. Casselgren and P. A. Petrosyan, *Improper interval edge colorings of graphs*,
*Discrete Applied Mathematics* **305** (2021), 164--178): every finite complete multipartite
simple graph `completeMultipartiteGraph V` has interval coloring impropriety at most `2`. -/
@[expose] def MultipartiteImproperIntervalConjecture.{u, v} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (V : ι → Type v) [∀ i, Finite (V i)],
    (completeMultipartiteGraph V).intervalColoringImpropriety ≤ 2

/-- Definitional expansion of `SimpleGraph.MultipartiteImproperIntervalConjecture`. -/
theorem multipartiteImproperIntervalConjecture_def.{u, v} :
    MultipartiteImproperIntervalConjecture.{u, v} =
      (∀ {ι : Type u} [Fintype ι] (V : ι → Type v) [∀ i, Finite (V i)],
        (completeMultipartiteGraph V).intervalColoringImpropriety ≤ 2) := rfl

/-- Unfolding characterization of `SimpleGraph.MultipartiteImproperIntervalConjecture`. -/
@[simp, grind =]
theorem multipartiteImproperIntervalConjecture_iff.{u, v} :
    MultipartiteImproperIntervalConjecture.{u, v} ↔
      ∀ {ι : Type u} [Fintype ι] (V : ι → Type v) [∀ i, Finite (V i)],
        (completeMultipartiteGraph V).intervalColoringImpropriety ≤ 2 := Iff.rfl

/-- **Casselgren--Petrosyan `2`-Tree Improper Interval Coloring Conjecture**
(C. J. Casselgren and P. A. Petrosyan, *Improper interval edge colorings of graphs*,
*Discrete Applied Mathematics* **305** (2021), 164--178): every finite `2`-tree has interval
coloring impropriety at most `2`. -/
@[expose] def TwoTreeImproperIntervalConjecture.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V), G.IsTwoTree → G.intervalColoringImpropriety ≤ 2

/-- Definitional expansion of `SimpleGraph.TwoTreeImproperIntervalConjecture`. -/
theorem twoTreeImproperIntervalConjecture_def.{u} :
    TwoTreeImproperIntervalConjecture.{u} =
      (∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsTwoTree → G.intervalColoringImpropriety ≤ 2) := rfl

/-- Unfolding characterization of `SimpleGraph.TwoTreeImproperIntervalConjecture`. -/
@[simp, grind =]
theorem twoTreeImproperIntervalConjecture_iff.{u} :
    TwoTreeImproperIntervalConjecture.{u} ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsTwoTree → G.intervalColoringImpropriety ≤ 2 := Iff.rfl

/-- **Casselgren--Petrosyan Outerplanar Improper Interval Coloring Conjecture**
(C. J. Casselgren and P. A. Petrosyan, *Improper interval edge colorings of graphs*,
*Discrete Applied Mathematics* **305** (2021), 164--178): every finite outerplanar simple graph
has interval coloring impropriety at most `2`. -/
@[expose] def OuterplanarImproperIntervalConjecture.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    G.IsOuterplanar → G.intervalColoringImpropriety ≤ 2

/-- Definitional expansion of `SimpleGraph.OuterplanarImproperIntervalConjecture`. -/
theorem outerplanarImproperIntervalConjecture_def.{u} :
    OuterplanarImproperIntervalConjecture.{u} =
      (∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsOuterplanar → G.intervalColoringImpropriety ≤ 2) := rfl

/-- Unfolding characterization of `SimpleGraph.OuterplanarImproperIntervalConjecture`. -/
@[simp, grind =]
theorem outerplanarImproperIntervalConjecture_iff.{u} :
    OuterplanarImproperIntervalConjecture.{u} ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsOuterplanar → G.intervalColoringImpropriety ≤ 2 := Iff.rfl

end OpenConjectures

end SimpleGraph
