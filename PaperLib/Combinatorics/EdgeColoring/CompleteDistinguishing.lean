module

public import PaperLib.Combinatorics.EdgeColoring.BurrisSchelp

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Distinguishing Chromatic Indices of Complete Graphs (Mahéo–Saclé Theorem)

This module proves the exact evaluation of both the vertex-distinguishing chromatic index
$\chi'_{\mathrm{vd}}(K_V)$ and the sum-distinguishing chromatic index $\chi'_{\mathrm{sd}}(K_V)$
for finite complete graphs on $|V| \ge 3$ vertices due to Mahéo and Saclé, deduces the
unconditional validity of the Burris–Schelp conjecture on all finite complete graphs, and provides
concrete sharpness and separation witnesses on $K_2$, $K_3$, $K_4$, and $C_4$.

## Main declarations

- `SimpleGraph.burrisSchelpBound_top`: $\pi(K_V) = |V|$ for $|V| \ge 3$.
- `SimpleGraph.vdChromaticIndex_top_fin`, `SimpleGraph.vdChromaticIndex_top`:
  $\chi'_{\mathrm{vd}}(K_V) = |V|$ (`Odd |V|`) or $|V| + 1$ (`Even |V|`) for $|V| \ge 3$.
- `SimpleGraph.sdChromaticIndex_top_fin`, `SimpleGraph.sdChromaticIndex_top`:
  $\chi'_{\mathrm{sd}}(K_V) = |V|$ (`Odd |V|`) or $|V| + 1$ (`Even |V|`) for $|V| \ge 3$.
- `SimpleGraph.burrisSchelpConjectureFor_top`: unconditional Burris–Schelp conjecture on `⊤`.
- `SimpleGraph.vdChromaticIndex_top_fin_two`, `SimpleGraph.sdChromaticIndex_top_fin_two`,
  `SimpleGraph.vdChromaticIndex_and_sdChromaticIndex_top_fin_three`,
  `SimpleGraph.vdChromaticIndex_and_sdChromaticIndex_top_fin_four`,
  `SimpleGraph.vdChromaticIndex_and_sdChromaticIndex_cycleGraph_four`.

## References

* Yuping Gao Songling Shan Guanghui Wang, *Vertex‐Distinguishing and Sum‐Distinguishing Edge
  Coloring of Regular Graphs*, arXiv:2412.05352 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Complete Graphs $K_n$ ($n \ge 3$): Mahéo–Saclé Theorem -/

section CompleteGraphs

private lemma add_mod_eq_ite {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_right_inj {n a : ℕ} (ha : a < n) {b c : ℕ} (hb : b < n) (hc : c < n)
    (heq : (a + b) % n = (a + c) % n) : b = c := by
  rw [add_mod_eq_ite ha hb, add_mod_eq_ite ha hc] at heq
  split_ifs at heq <;> omega

private lemma two_mul_mod_inj_of_odd {n : ℕ} (hodd : Odd n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (heq : (2 * a) % n = (2 * b) % n) : a = b := by
  rcases hodd with ⟨k, rfl⟩
  have h1 : 2 * a = a + a := by omega
  have h2 : 2 * b = b + b := by omega
  rw [h1, h2, add_mod_eq_ite ha ha, add_mod_eq_ite hb hb] at heq
  split_ifs at heq <;> omega

private lemma sum_fin_perm_eq {n : ℕ} (g : Fin n → Fin n) (hg : Function.Injective g)
    (F : Fin n → ℕ) : ∑ y : Fin n, F (g y) = ∑ z : Fin n, F z :=
  Equiv.sum_comp
    (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩)) F

private lemma sum_neighborFinset_top_eq_erase {W : Type*} [Fintype W] [DecidableEq W]
    (φ : (⊤ : SimpleGraph W).EdgeLabeling ℕ) (f : W → W → ℕ)
    (hf : ∀ (x y : W) (h : (⊤ : SimpleGraph W).Adj x y), φ ⟨s(x, y), h⟩ = f x y) (u : W) :
    (⊤ : SimpleGraph W).inducedWeight φ u = ∑ v ∈ Finset.univ.erase u, f u v := by
  rw [(⊤ : SimpleGraph W).inducedWeight_eq_sum_neighborFinset φ u]
  refine Finset.sum_bij (fun w _ ↦ w.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    (fun w _ ↦ hf u w.val _)
  · intro w _
    exact Finset.mem_erase.mpr
      ⟨((mem_neighborFinset (⊤ : SimpleGraph W) u w.val).mp w.property).symm, Finset.mem_univ _⟩
  · intro v hv
    exact ⟨⟨v, (mem_neighborFinset (⊤ : SimpleGraph W) u v).mpr (Finset.mem_erase.mp hv).1.symm⟩,
      Finset.mem_attach _ _, rfl⟩

/-- On a complete graph `⊤` on `n ≥ 3` vertices, `burrisSchelpBound = n`. -/
theorem burrisSchelpBound_top {V : Type*} [Fintype V] (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).burrisSchelpBound = Fintype.card V := by
  classical
  let n := Fintype.card V
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = n - 1 := fun v ↦ by
    have hnb : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [eq_comm]
    rw [← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hcnt : PaperLib.SimpleGraph.degreeMultiplicity (⊤ : SimpleGraph V) (n - 1) = n := by
    rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter,
      Finset.filter_true_of_mem (fun v _ ↦ hdeg v), Finset.card_univ]
  have h0 : PaperLib.SimpleGraph.degreeMultiplicity (⊤ : SimpleGraph V) 0 ≤ 1 := by
    have hz : PaperLib.SimpleGraph.degreeMultiplicity (⊤ : SimpleGraph V) 0 = 0 := by
      rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      exact fun v _ hv ↦ by rw [hdeg v] at hv; omega
    omega
  refine le_antisymm (burrisSchelpBound_le_card h0) ?_
  have hchoose : n ≤ (⊤ : SimpleGraph V).burrisSchelpBound.choose (n - 1) := by
    simpa [hcnt] using
      (⊤ : SimpleGraph V).degreeMultiplicity_le_choose_burrisSchelpBound h0 (n - 1)
  by_contra hlt
  rcases lt_or_eq_of_le (show (⊤ : SimpleGraph V).burrisSchelpBound ≤ n - 1 by omega) with h | h
  · rw [Nat.choose_eq_zero_of_lt h] at hchoose; omega
  · rw [h, Nat.choose_self] at hchoose; omega

private lemma not_exists_isVDEdgeKColoring_top_fin_self_of_even {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) :
    ¬ ∃ φ : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ,
        (⊤ : SimpleGraph (Fin n)).IsVDEdgeKColoring n φ := by
  rintro ⟨φ, hφ⟩
  let S : Fin n → Finset ℕ := fun v ↦ (φ.finite_incidentColorSet v).toFinset
  have hS_sub : ∀ v : Fin n, S v ⊆ Finset.Icc 1 n := fun v _ hc ↦
    Finset.mem_Icc.mpr
      (hφ.isEdgeKColoring.incidentColorSet_subset_Icc v ((Set.Finite.mem_toFinset _).mp hc))
  have hex_miss : ∀ v : Fin n, ∃ i : Fin n, S v = (Finset.Icc 1 n).erase (i.val + 1) := fun v ↦ by
    have hcard : (Finset.Icc 1 n \ S v).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hS_sub v), Nat.card_Icc, ← Set.ncard_coe_finset,
        Set.Finite.coe_toFinset,
        hφ.isProperEdgeColoring.ncard_incidentColorSet_eq_degree v]
      simp; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨⟨hc1, hcn⟩, hnotS⟩ := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).imp_left
      Finset.mem_Icc.mp
    refine ⟨⟨c - 1, by omega⟩, ?_⟩
    rw [show c - 1 + 1 = c by omega]
    exact Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_erase.mpr
      ⟨fun hxc ↦ hnotS (hxc ▸ hx), hS_sub v hx⟩, fun hx ↦ by
        obtain ⟨hxc, hxIcc⟩ := Finset.mem_erase.mp hx
        by_contra hnx
        exact hxc (Finset.mem_singleton.mp (hc ▸ Finset.mem_sdiff.mpr ⟨hxIcc, hnx⟩))⟩
  choose miss hmiss using hex_miss
  have hmiss_inj : Function.Injective miss := fun u v huv ↦ hφ.injective_incidentColorSet (by
    simpa [S] using congrArg (fun s : Finset ℕ ↦ (s : Set ℕ))
      (by rw [hmiss u, hmiss v, huv] : S u = S v))
  obtain ⟨v₀, hv₀⟩ := ((Fintype.bijective_iff_injective_and_card miss).mpr ⟨hmiss_inj, rfl⟩).2
    ⟨0, by omega⟩
  let H := φ.labelGraph 1
  have hdeg_v₀ : H.degree v₀ = 0 := by
    rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have h1_S : 1 ∈ S v₀ := (Set.Finite.mem_toFinset _).mpr
      (EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mpr
        ⟨w, (H.mem_neighborFinset v₀ w).mp hw⟩)
    rw [hmiss v₀, hv₀] at h1_S; exact (Finset.mem_erase.mp h1_S).1 rfl
  have hdeg_other : ∀ v : Fin n, v ≠ v₀ → H.degree v = 1 := fun v hv_ne ↦ by
    have h1_S : 1 ∈ S v := by
      rw [hmiss v]
      refine Finset.mem_erase.mpr ⟨fun h1 ↦ hv_ne (hmiss_inj (Fin.ext ?_)),
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have hA : (miss v).val + 1 = 1 := h1.symm
      have hB : (miss v₀).val = 0 := congrArg Fin.val hv₀
      omega
    obtain ⟨w, hvw⟩ := EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mp
      ((Set.Finite.mem_toFinset _).mp h1_S)
    rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨w, Finset.ext fun u ↦ ?_⟩
    rw [H.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun hvu ↦ ?_, fun huw ↦ huw ▸ hvw⟩
    obtain ⟨hadj₁, hcol₁⟩ := (EdgeLabeling.labelGraph_adj v u).mp hvu
    obtain ⟨hadj₂, hcol₂⟩ := (EdgeLabeling.labelGraph_adj v w).mp hvw
    exact isProperEdgeColoring_iff_forall_adj.mp hφ.isProperEdgeColoring v u w hadj₁ hadj₂
      (hcol₁.trans hcol₂.symm)
  have hsum : ∑ v : Fin n, H.degree v = n - 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun v ↦ H.degree v) (Finset.mem_univ v₀), hdeg_v₀,
      zero_add, Finset.sum_congr rfl fun v hv ↦ hdeg_other v (Finset.mem_erase.mp hv).1]; simp
  have := H.sum_degrees_eq_twice_card_edges
  rcases heven with ⟨k, rfl⟩; omega

private lemma exists_isSDEdgeKColoring_top_fin_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ φ : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ,
      (⊤ : SimpleGraph (Fin n)).IsSDEdgeKColoring n φ := by
  let f : Fin n → Fin n → ℕ := fun x y ↦ ((x.val + y.val) % n) + 1
  let φ : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun x y _ ↦ f x y) (fun x y _ ↦ by dsimp [f]; rw [Nat.add_comm y.val x.val])
  have hφ_apply : ∀ (x y : Fin n) (h : (⊤ : SimpleGraph (Fin n)).Adj x y),
      φ ⟨s(x, y), h⟩ = f x y := fun x y h ↦ EdgeLabeling.get_mk _ _ x y h
  have hprop : (⊤ : SimpleGraph (Fin n)).IsProperEdgeColoring φ :=
    isProperEdgeColoring_iff_forall_adj.mpr fun v w₁ w₂ h₁ h₂ hcol ↦ by
      rw [hφ_apply, hφ_apply] at hcol; dsimp [f] at hcol
      exact Fin.ext (add_mod_right_inj v.isLt w₁.isLt w₂.isLt (by omega))
  have hmem : ∀ e, φ e ∈ Set.Icc 1 n := fun ⟨e, he⟩ ↦ Sym2.inductionOn e (fun x y hxy ↦ by
    rw [hφ_apply x y hxy]; dsimp [f]
    have := Nat.mod_lt (x.val + y.val) (by omega : 0 < n); exact ⟨by omega, by omega⟩) he
  refine ⟨φ, isSDEdgeKColoring_iff.mpr ⟨isEdgeKColoring_iff.mpr ⟨hprop, hmem⟩, fun x₁ x₂ hw ↦ ?_⟩⟩
  have hweight : ∀ x : Fin n,
      f x x + (⊤ : SimpleGraph (Fin n)).inducedWeight φ x = ∑ z : Fin n, (z.val + 1) := fun x ↦ by
    rw [sum_neighborFinset_top_eq_erase φ f hφ_apply x,
      Finset.add_sum_erase Finset.univ (fun y ↦ f x y) (Finset.mem_univ x)]
    exact sum_fin_perm_eq (fun y ↦ ⟨(x.val + y.val) % n, Nat.mod_lt _ (by omega)⟩)
      (fun y₁ y₂ h ↦ Fin.ext (add_mod_right_inj x.isLt y₁.isLt y₂.isLt (congrArg Fin.val h)))
      (fun z ↦ z.val + 1)
  have hf_eq : f x₁ x₁ = f x₂ x₂ := by have := hweight x₁; have := hweight x₂; omega
  dsimp [f] at hf_eq
  exact Fin.ext (two_mul_mod_inj_of_odd hodd x₁.isLt x₂.isLt
    (by rw [show 2 * x₁.val = x₁.val + x₁.val by omega,
          show 2 * x₂.val = x₂.val + x₂.val by omega]; omega))

private def evenAuxColor (N : ℕ) : Option (Fin N) → Option (Fin N) → ℕ
  | none, none => 0
  | none, some x => ((2 * x.val) % N) + 1
  | some x, none => ((2 * x.val) % N) + 1
  | some x, some y => ((x.val + y.val) % N) + 1

private lemma evenAuxColor_symm (N : ℕ) (u v : Option (Fin N)) :
    evenAuxColor N v u = evenAuxColor N u v := by
  cases u <;> cases v <;> simp [evenAuxColor, Nat.add_comm]

private def evenAuxLabeling (N : ℕ) : (⊤ : SimpleGraph (Option (Fin N))).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ evenAuxColor N u v) (fun u v _ ↦ evenAuxColor_symm N u v)

private lemma evenAuxLabeling_apply (N : ℕ) (u v : Option (Fin N))
    (h : (⊤ : SimpleGraph (Option (Fin N))).Adj u v) :
    evenAuxLabeling N ⟨s(u, v), h⟩ = evenAuxColor N u v :=
  EdgeLabeling.get_mk _ _ u v h

private lemma isEdgeKColoring_evenAux {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    (⊤ : SimpleGraph (Option (Fin N))).IsEdgeKColoring N (evenAuxLabeling N) ∧
      ∀ u : Option (Fin N),
        (⊤ : SimpleGraph (Option (Fin N))).inducedWeight (evenAuxLabeling N) u =
          ∑ z : Fin N, (z.val + 1) := by
  have hprop : (⊤ : SimpleGraph (Option (Fin N))).IsProperEdgeColoring (evenAuxLabeling N) := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro u v₁ v₂ h₁ h₂ hcol
    rw [evenAuxLabeling_apply, evenAuxLabeling_apply] at hcol
    rcases u with _ | x <;> rcases v₁ with _ | y₁ <;> rcases v₂ with _ | y₂
    · exact (h₁ rfl).elim
    · exact (h₁ rfl).elim
    · exact (h₂ rfl).elim
    · dsimp [evenAuxColor] at hcol
      exact congrArg some (Fin.ext (two_mul_mod_inj_of_odd hodd y₁.isLt y₂.isLt (by omega)))
    · rfl
    · dsimp [evenAuxColor] at hcol
      have hx2 : 2 * x.val = x.val + x.val := by omega
      rw [hx2] at hcol
      exact (h₂ (congrArg some
        (Fin.ext (add_mod_right_inj x.isLt x.isLt y₂.isLt (by omega))))).elim
    · dsimp [evenAuxColor] at hcol
      have hx2 : 2 * x.val = x.val + x.val := by omega
      rw [hx2] at hcol
      exact (h₁ (congrArg some
        (Fin.ext (add_mod_right_inj x.isLt y₁.isLt x.isLt (by omega)).symm))).elim
    · dsimp [evenAuxColor] at hcol
      exact congrArg some (Fin.ext (add_mod_right_inj x.isLt y₁.isLt y₂.isLt (by omega)))
  have hmem : ∀ e, evenAuxLabeling N e ∈ Set.Icc 1 N := fun ⟨e, he⟩ ↦
    Sym2.inductionOn e (fun u v huv ↦ by
      rw [evenAuxLabeling_apply N u v huv]
      rcases u with _ | x <;> rcases v with _ | y
      · exact (huv rfl).elim
      · dsimp [evenAuxColor]
        have := Nat.mod_lt (2 * y.val) (by omega : 0 < N); exact ⟨by omega, by omega⟩
      · dsimp [evenAuxColor]
        have := Nat.mod_lt (2 * x.val) (by omega : 0 < N); exact ⟨by omega, by omega⟩
      · dsimp [evenAuxColor]
        have := Nat.mod_lt (x.val + y.val) (by omega : 0 < N); exact ⟨by omega, by omega⟩) he
  refine ⟨isEdgeKColoring_iff.mpr ⟨hprop, hmem⟩, fun u ↦ ?_⟩
  rw [sum_neighborFinset_top_eq_erase (evenAuxLabeling N) (evenAuxColor N)
    (evenAuxLabeling_apply N) u]
  rcases u with _ | x
  · rw [(Finset.sum_bij (fun y _ ↦ (some y : Option (Fin N)))
      (fun y _ ↦ Finset.mem_erase.mpr ⟨Option.some_ne_none y, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Option.some.inj h)
      (fun v hv ↦ Option.casesOn v (fun h ↦ ((Finset.mem_erase.mp h).1 rfl).elim)
        (fun y _ ↦ ⟨y, Finset.mem_univ y, rfl⟩) hv) (fun _ _ ↦ rfl)).symm]
    exact sum_fin_perm_eq (fun y ↦ ⟨(2 * y.val) % N, Nat.mod_lt _ (by omega)⟩)
      (fun y₁ y₂ h ↦ Fin.ext (two_mul_mod_inj_of_odd hodd y₁.isLt y₂.isLt (congrArg Fin.val h)))
      (fun z ↦ z.val + 1)
  · have hbij : ∑ v ∈ Finset.univ.erase (some x : Option (Fin N)), evenAuxColor N (some x) v =
        ∑ y : Fin N, (((x.val + y.val) % N) + 1) := by
      refine (Finset.sum_bij (fun y _ ↦ if y = x then none else some y)
        (fun y _ ↦ by by_cases hyx : y = x <;> simp [hyx])
        (fun y₁ _ y₂ _ heq ↦ by by_cases h₁ : y₁ = x <;> by_cases h₂ : y₂ = x <;> simp_all)
        ?_ ?_).symm
      · rintro (_ | y) hv
        · exact ⟨x, Finset.mem_univ x, by simp⟩
        · have hyx : y ≠ x := fun h ↦ (Finset.mem_erase.mp hv).1 (congrArg some h)
          exact ⟨y, Finset.mem_univ y, by simp [hyx]⟩
      · intro y _
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte, evenAuxColor]
          have hx2 : 2 * y.val = y.val + y.val := by omega
          rw [hx2]
        · simp [hyx, evenAuxColor]
    rw [hbij]
    exact sum_fin_perm_eq (fun y ↦ ⟨(x.val + y.val) % N, Nat.mod_lt _ (by omega)⟩)
      (fun y₁ y₂ h ↦ Fin.ext (add_mod_right_inj x.isLt y₁.isLt y₂.isLt (congrArg Fin.val h)))
      (fun z ↦ z.val + 1)

private lemma exists_isSDEdgeKColoring_top_fin_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ∃ φ : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ,
      (⊤ : SimpleGraph (Fin n)).IsSDEdgeKColoring (n + 1) φ := by
  let N := n + 1
  have hN : 5 ≤ N := by omega
  have hoddN : Odd N := by rcases heven with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  obtain ⟨hψ_col, hψ_wt⟩ := isEdgeKColoring_evenAux (by omega : 3 ≤ N) hoddN
  let ι : Fin n → Option (Fin N) := fun i ↦
    if i.val = 0 then none else some ⟨i.val + 1, by have := i.isLt; omega⟩
  have hι_inj : Function.Injective ι := fun i j hij ↦ by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp_all [ι, Fin.ext_iff]
  let hom : (⊤ : SimpleGraph (Fin n)) →g (⊤ : SimpleGraph (Option (Fin N))) :=
    ⟨ι, fun h ↦ hι_inj.ne h⟩
  let φ : (⊤ : SimpleGraph (Fin n)).EdgeLabeling ℕ := (evenAuxLabeling N).pullback hom
  let a₀ : Option (Fin N) := some ⟨0, by omega⟩
  let a₁ : Option (Fin N) := some ⟨1, by omega⟩
  have ha₀₁ : a₀ ≠ a₁ := by simp [a₀, a₁]
  have hι_ne₀ : ∀ i : Fin n, ι i ≠ a₀ := fun i ↦ by by_cases h : i.val = 0 <;> simp [ι, a₀, h]
  have hι_ne₁ : ∀ i : Fin n, ι i ≠ a₁ := fun i ↦ by
    by_cases h : i.val = 0
    · simp [ι, a₁, h]
    · simp only [ι, a₁, h, ↓reduceIte, ne_eq, Option.some.injEq, Fin.ext_iff]; omega
  have himg : Finset.univ.image ι = (Finset.univ.erase a₀).erase a₁ := by
    ext u
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨hi ▸ hι_ne₁ i, hi ▸ hι_ne₀ i⟩, fun ⟨hu₁, hu₀⟩ ↦ ?_⟩
    rcases u with _ | z
    · exact ⟨⟨0, by omega⟩, by simp [ι]⟩
    · have hz0 : z.val ≠ 0 := fun h ↦ hu₀ (congrArg some (Fin.ext h))
      have hz1 : z.val ≠ 1 := fun h ↦ hu₁ (congrArg some (Fin.ext h))
      have hz_lt : z.val < n + 1 := z.isLt
      have hne0 : z.val - 1 ≠ 0 := by omega
      exact ⟨⟨z.val - 1, by omega⟩, by
        simp only [ι, hne0, ↓reduceIte, Option.some.injEq, Fin.ext_iff]; omega⟩
  let missSum : Fin n → ℕ := fun i ↦ evenAuxColor N (ι i) a₀ + evenAuxColor N (ι i) a₁
  have hwt_eq : ∀ i : Fin n,
      missSum i + (⊤ : SimpleGraph (Fin n)).inducedWeight φ i = ∑ z : Fin N, (z.val + 1) := by
    intro i
    rw [← hψ_wt (ι i),
      sum_neighborFinset_top_eq_erase φ (fun x y ↦ evenAuxColor N (ι x) (ι y))
        (fun x y hxy ↦ evenAuxLabeling_apply N (ι x) (ι y) (hι_inj.ne hxy)) i,
      sum_neighborFinset_top_eq_erase (evenAuxLabeling N) (evenAuxColor N)
        (evenAuxLabeling_apply N) (ι i)]
    have hsum_sub : ∑ y ∈ Finset.univ.erase i, evenAuxColor N (ι i) (ι y) =
        ∑ v ∈ ((Finset.univ.erase (ι i)).erase a₀).erase a₁, evenAuxColor N (ι i) v := by
      have hcomm : ((Finset.univ.erase a₀).erase a₁).erase (ι i) =
          ((Finset.univ.erase (ι i)).erase a₀).erase a₁ := by
        ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [← hcomm, ← himg]
      refine Finset.sum_bij (fun y _ ↦ ι y) ?_ (fun _ _ _ _ h ↦ hι_inj h) ?_ (fun _ _ ↦ rfl)
      · exact fun y hy ↦ Finset.mem_erase.mpr
          ⟨hι_inj.ne (Finset.mem_erase.mp hy).1, Finset.mem_image_of_mem ι (Finset.mem_univ y)⟩
      · intro v hv
        obtain ⟨hvi, y, _, rfl⟩ := (Finset.mem_erase.mp hv).imp_right Finset.mem_image.mp
        exact ⟨y, Finset.mem_erase.mpr ⟨fun h ↦ hvi (congrArg ι h), Finset.mem_univ y⟩, rfl⟩
    rw [hsum_sub]
    have ha₁_mem : a₁ ∈ (Finset.univ.erase (ι i)).erase a₀ :=
      Finset.mem_erase.mpr ⟨ha₀₁.symm, Finset.mem_erase.mpr ⟨(hι_ne₁ i).symm, Finset.mem_univ _⟩⟩
    have ha₀_mem : a₀ ∈ Finset.univ.erase (ι i) :=
      Finset.mem_erase.mpr ⟨(hι_ne₀ i).symm, Finset.mem_univ _⟩
    have := Finset.add_sum_erase ((Finset.univ.erase (ι i)).erase a₀)
      (fun v ↦ evenAuxColor N (ι i) v) ha₁_mem
    have := Finset.add_sum_erase (Finset.univ.erase (ι i))
      (fun v ↦ evenAuxColor N (ι i) v) ha₀_mem
    dsimp [missSum]; omega
  have hmiss_val : ∀ i : Fin n,
      missSum i = if i.val = 0 then 4 else if i.val = n - 1 then n + 2 else 2 * i.val + 5 := by
    intro i
    have hi_lt : i.val < n := i.isLt
    by_cases h0 : i.val = 0
    · simp only [missSum, ι, a₀, a₁, h0, ↓reduceIte, evenAuxColor, Nat.mul_zero, Nat.zero_mod]
      rw [Nat.mod_eq_of_lt (by omega : 2 * 1 < N)]
    · simp only [missSum, ι, a₀, a₁, h0, ↓reduceIte, evenAuxColor]
      by_cases hlast : i.val = n - 1
      · simp only [hlast, ↓reduceIte]
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub, Nat.add_zero, Nat.mod_eq_of_lt (by omega : n < N), Nat.mod_self]
      · simp only [hlast, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega : i.val + 1 + 0 < N),
          Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < N)]; omega
  refine ⟨φ, isSDEdgeKColoring_iff.mpr
    ⟨hψ_col.pullback_of_injective hom hι_inj, fun i j hw ↦ ?_⟩⟩
  have hm_eq : missSum i = missSum j := by have := hwt_eq i; have := hwt_eq j; omega
  rw [hmiss_val i, hmiss_val j] at hm_eq
  rcases heven with ⟨m, rfl⟩
  have hi_lt : i.val < m + m := i.isLt; have hj_lt : j.val < m + m := j.isLt
  split_ifs at hm_eq <;> exact Fin.ext (by omega)

private lemma sdChromaticIndex_top_fin_le {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).sdChromaticIndex ≤
      if Odd n then (n : ℕ∞) else (n + 1 : ℕ∞) := by
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]
    obtain ⟨φ, hφ⟩ := exists_isSDEdgeKColoring_top_fin_of_odd hn hodd
    exact sdChromaticIndex_le_of_isSDEdgeKColoring hφ
  · simp only [hodd, ↓reduceIte, ← Nat.cast_add_one]
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨φ, hφ⟩ := exists_isSDEdgeKColoring_top_fin_of_even
      (by rcases heven with ⟨k, rfl⟩; omega) heven
    exact sdChromaticIndex_le_of_isSDEdgeKColoring hφ

private lemma le_vdChromaticIndex_top_fin {n : ℕ} (hn : 3 ≤ n) :
    (if Odd n then (n : ℕ∞) else (n + 1 : ℕ∞)) ≤
      (⊤ : SimpleGraph (Fin n)).vdChromaticIndex := by
  have hlow_n : (n : ℕ∞) ≤ (⊤ : SimpleGraph (Fin n)).vdChromaticIndex := by
    have hb := (⊤ : SimpleGraph (Fin n)).burrisSchelpBound_le_vdChromaticIndex
    rwa [burrisSchelpBound_top (by simpa using hn), Fintype.card_fin] at hb
  by_cases hodd : Odd n
  · simpa [hodd] using hlow_n
  · simp only [hodd, ↓reduceIte, ← Nat.cast_add_one, le_vdChromaticIndex_iff]
    intro m ψ hψ
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hn4 : 4 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    have hnm : n ≤ m :=
      Nat.cast_le.mp (hlow_n.trans (vdChromaticIndex_le_of_isVDEdgeKColoring hψ))
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact (not_exists_isVDEdgeKColoring_top_fin_self_of_even hn4 heven ⟨ψ, hψ⟩).elim
    · exact Nat.cast_le.mpr (by omega)

/-- Vertex-distinguishing chromatic index of `⊤ : SimpleGraph (Fin n)` for `3 ≤ n`
(Mahéo–Saclé): `n` if `Odd n`, and `n + 1` if `Even n`. -/
theorem vdChromaticIndex_top_fin {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).vdChromaticIndex =
      if Odd n then (n : ℕ∞) else (n + 1 : ℕ∞) :=
  le_antisymm
    ((⊤ : SimpleGraph (Fin n)).vdChromaticIndex_le_sdChromaticIndex.trans
      (sdChromaticIndex_top_fin_le hn))
    (le_vdChromaticIndex_top_fin hn)

/-- Sum-distinguishing chromatic index of `⊤ : SimpleGraph (Fin n)` for `3 ≤ n`
(Mahéo–Saclé): `n` if `Odd n`, and `n + 1` if `Even n`. -/
theorem sdChromaticIndex_top_fin {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).sdChromaticIndex =
      if Odd n then (n : ℕ∞) else (n + 1 : ℕ∞) :=
  le_antisymm (sdChromaticIndex_top_fin_le hn)
    ((le_vdChromaticIndex_top_fin hn).trans
      (⊤ : SimpleGraph (Fin n)).vdChromaticIndex_le_sdChromaticIndex)

/-- Mahéo–Saclé theorem for complete graphs: for every finite vertex type `V` with
`3 ≤ Fintype.card V`, `(⊤ : SimpleGraph V).vdChromaticIndex` equals `Fintype.card V` when
`Fintype.card V` is odd and `Fintype.card V + 1` when `Fintype.card V` is even. -/
theorem vdChromaticIndex_top {V : Type*} [Fintype V] (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).vdChromaticIndex =
      if Odd (Fintype.card V) then (Fintype.card V : ℕ∞) else (Fintype.card V + 1 : ℕ∞) := by
  let ψ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    Iso.completeGraph (Fintype.equivFin V)
  rw [ψ.vdChromaticIndex_eq, vdChromaticIndex_top_fin hcard]

/-- Mahéo–Saclé theorem for complete graphs: for every finite vertex type `V` with
`3 ≤ Fintype.card V`, `(⊤ : SimpleGraph V).sdChromaticIndex` equals `Fintype.card V` when
`Fintype.card V` is odd and `Fintype.card V + 1` when `Fintype.card V` is even. -/
theorem sdChromaticIndex_top {V : Type*} [Fintype V] (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).sdChromaticIndex =
      if Odd (Fintype.card V) then (Fintype.card V : ℕ∞) else (Fintype.card V + 1 : ℕ∞) := by
  let ψ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    Iso.completeGraph (Fintype.equivFin V)
  rw [ψ.sdChromaticIndex_eq, sdChromaticIndex_top_fin hcard]

/-- The complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) is not distinguishing-admissible
(it consists of a single isolated edge). -/
theorem not_isDistinguishingAdmissible_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsDistinguishingAdmissible :=
  not_isDistinguishingAdmissible_top_fin_two_and_top_fin_three.1

/-- Every finite complete graph `(⊤ : SimpleGraph V)` satisfies the Burris–Schelp conjecture
unconditionally (for all `Fintype.card V`, including `0, 1, 2` and `≥ 3`). -/
theorem burrisSchelpConjectureFor_top {V : Type*} [Finite V] :
    (⊤ : SimpleGraph V).BurrisSchelpConjectureFor := by
  classical
  have := Fintype.ofFinite V
  rw [burrisSchelpConjectureFor_iff]; intro hadm
  by_cases h3 : 3 ≤ Fintype.card V
  · rw [vdChromaticIndex_top h3, burrisSchelpBound_top h3]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rcases eq_or_lt_of_le (show Fintype.card V ≤ 2 by omega) with hcard2 | hlt2
    · exact absurd ((Iso.completeGraph (Fintype.equivFinOfCardEq hcard2)
        ).isDistinguishingAdmissible_iff.mp hadm) not_isDistinguishingAdmissible_top_fin_two
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hempty : IsEmpty (⊤ : SimpleGraph V).edgeSet :=
        ⟨fun ⟨e, he⟩ ↦ Sym2.inductionOn e (fun x y hxy ↦ hxy (Subsingleton.elim x y)) he⟩
      have hvd0 : (⊤ : SimpleGraph V).vdChromaticIndex = 0 := by
        rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, vdChromaticIndex_le_iff]
        exact ⟨isEmptyElim, isVDEdgeKColoring_iff.mpr
          ⟨isEdgeKColoring_iff.mpr
            ⟨fun e ↦ (hempty.false e).elim, fun e ↦ (hempty.false e).elim⟩,
            fun x y _ ↦ Subsingleton.elim x y⟩⟩
      have hbs0 : (⊤ : SimpleGraph V).burrisSchelpBound = 0 := by
        rw [burrisSchelpBound_def]
        exact Nat.le_zero.mp (Nat.sInf_le fun d ↦ by
          rcases d.eq_zero_or_pos with rfl | _
          · simpa using hadm.degreeMultiplicity_zero_le_one
          · rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter,
              Finset.filter_eq_empty_iff.mpr fun x _ _ ↦ by
                have := (⊤ : SimpleGraph V).degree_lt_card_verts x; omega]
            simp)
      rw [hvd0, hbs0]; exact Or.inl rfl

end CompleteGraphs

/-! ### 2. Concrete Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness of `3 ≤ Fintype.card V` in `vdChromaticIndex_top`: `χ'_{vd}(K_2) = ⊤`. -/
theorem vdChromaticIndex_top_fin_two : (⊤ : SimpleGraph (Fin 2)).vdChromaticIndex = ⊤ :=
  vdChromaticIndex_eq_top_iff_not_isDistinguishingAdmissible.mpr
    not_isDistinguishingAdmissible_top_fin_two

/-- Sharpness of `3 ≤ Fintype.card V` in `sdChromaticIndex_top`: `χ'_{sd}(K_2) = ⊤`. -/
theorem sdChromaticIndex_top_fin_two : (⊤ : SimpleGraph (Fin 2)).sdChromaticIndex = ⊤ :=
  sdChromaticIndex_eq_top_iff_not_isDistinguishingAdmissible.mpr
    not_isDistinguishingAdmissible_top_fin_two

/-- Exact evaluation on `K_3` (`Fin 3`), realizing the `π(G)` branch of Burris–Schelp. -/
theorem vdChromaticIndex_and_sdChromaticIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).burrisSchelpBound = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).vdChromaticIndex = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).sdChromaticIndex = 3 :=
  have hodd : Odd 3 := ⟨1, rfl⟩
  ⟨by simpa using burrisSchelpBound_top (V := Fin 3) (by decide),
    by simpa [hodd] using vdChromaticIndex_top_fin (n := 3) (by decide),
    by simpa [hodd] using sdChromaticIndex_top_fin (n := 3) (by decide)⟩

/-- Exact evaluation and strict separation on `K_4`: `χ'(K_4) = 3 < π(K_4) = 4 < χ'_{vd}(K_4) = 5`,
realizing the `π(G) + 1` branch of the Burris–Schelp conjecture. -/
theorem vdChromaticIndex_and_sdChromaticIndex_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).lineGraph.chromaticNumber = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).burrisSchelpBound = 4 ∧
      (⊤ : SimpleGraph (Fin 4)).vdChromaticIndex = 5 ∧
      (⊤ : SimpleGraph (Fin 4)).sdChromaticIndex = 5 :=
  have hnot_odd : ¬ Odd 4 := by decide
  have h41 : (4 : ℕ∞) + 1 = 5 := by norm_num
  ⟨chromaticNumber_lineGraph_top_fin_four,
    by simpa using burrisSchelpBound_top (V := Fin 4) (by decide),
    by simpa [hnot_odd, h41] using vdChromaticIndex_top_fin (n := 4) (by decide),
    by simpa [hnot_odd, h41] using sdChromaticIndex_top_fin (n := 4) (by decide)⟩

private def cycleFourColor (u v : Fin 4) : ℕ :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 1 | 1, 2 | 2, 1 => 2 | 2, 3 | 3, 2 => 4 | 3, 0 | 0, 3 => 3 | _, _ => 1

/-- Exact evaluation on the `2`-regular non-complete graph `cycleGraph 4` (`C_4` on `Fin 4`):
all hypotheses of `add_two_le_burrisSchelpBound_of_isRegularOfDegree` hold jointly, and the lower
bound `d + 2 = 4` is tight (`π(C_4) = χ'_{vd}(C_4) = χ'_{sd}(C_4) = 4`). -/
theorem vdChromaticIndex_and_sdChromaticIndex_cycleGraph_four :
    (cycleGraph 4).IsRegularOfDegree 2 ∧ cycleGraph 4 ≠ ⊤ ∧
      (cycleGraph 4).burrisSchelpBound = 4 ∧ (cycleGraph 4).vdChromaticIndex = 4 ∧
      (cycleGraph 4).sdChromaticIndex = 4 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hne : cycleGraph 4 ≠ ⊤ := by rw [ne_eq, cycleGraph_eq_top_iff]; omega
  have hbs_low := add_two_le_burrisSchelpBound_of_isRegularOfDegree hreg (by decide) hne
  have hvd_low : (4 : ℕ∞) ≤ (cycleGraph 4).vdChromaticIndex := by
    simpa [show (2 : ℕ∞) + 2 = 4 by norm_num] using
      add_two_le_vdChromaticIndex_of_isRegularOfDegree hreg (by decide) hne
  let φ : (cycleGraph 4).EdgeLabeling ℕ := EdgeLabeling.mk (fun u v _ ↦ cycleFourColor u v)
    (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> rfl)
  have hφ_apply : ∀ (u v : Fin 4) (h : (cycleGraph 4).Adj u v),
      φ ⟨s(u, v), h⟩ = cycleFourColor u v := fun u v h ↦ EdgeLabeling.get_mk _ _ u v h
  have hsd : (cycleGraph 4).IsSDEdgeKColoring 4 φ := by
    rw [isSDEdgeKColoring_iff, isEdgeKColoring_iff]
    refine ⟨⟨isProperEdgeColoring_iff_forall_adj.mpr fun v w₁ w₂ h₁ h₂ hcol ↦ ?_,
      fun ⟨e, he⟩ ↦ Sym2.inductionOn e (fun u v huv ↦ ?_) he⟩, fun u v huv ↦ ?_⟩
    · rw [hφ_apply, hφ_apply] at hcol
      have hw₁ : w₁ ∈ ({v - 1, v + 1} : Set (Fin 4)) := by
        rwa [← cycleGraph_neighborSet, mem_neighborSet]
      have hw₂ : w₂ ∈ ({v - 1, v + 1} : Set (Fin 4)) := by
        rwa [← cycleGraph_neighborSet, mem_neighborSet]
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · rfl
      · fin_cases v <;> cases hcol
      · fin_cases v <;> cases hcol
      · rfl
    · rw [hφ_apply u v huv]; dsimp [cycleFourColor]; split <;> exact ⟨by omega, by omega⟩
    · have hwt : ∀ x : Fin 4, (cycleGraph 4).inducedWeight φ x =
          cycleFourColor x (x - 1) + cycleFourColor x (x + 1) := fun x ↦ by
        rw [(cycleGraph 4).inducedWeight_eq_sum_neighborFinset φ x,
          ← Finset.sum_pair (by fin_cases x <;> decide : x - 1 ≠ x + 1)]
        refine Finset.sum_bij (fun w _ ↦ w.val)
          (fun w _ ↦ by simpa [cycleGraph_neighborFinset] using w.property)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, by simpa [cycleGraph_neighborFinset] using hy⟩,
            Finset.mem_attach _ _, rfl⟩)
          (fun w _ ↦ hφ_apply x w.val _)
      have hwt_val : ∀ x : Fin 4, (cycleGraph 4).inducedWeight φ x =
          match x.val with | 0 => 4 | 1 => 3 | 2 => 6 | _ => 7 := fun x ↦ by
        rw [hwt x]; fin_cases x <;> rfl
      rw [hwt_val u, hwt_val v] at huv; fin_cases u <;> fin_cases v <;> simp_all
  have hsd_le := sdChromaticIndex_le_of_isSDEdgeKColoring hsd
  have hvd_eq : (cycleGraph 4).vdChromaticIndex = 4 :=
    le_antisymm ((cycleGraph 4).vdChromaticIndex_le_sdChromaticIndex.trans hsd_le) hvd_low
  exact ⟨hreg, hne, le_antisymm (Nat.cast_le.mp
    (hvd_eq ▸ (cycleGraph 4).burrisSchelpBound_le_vdChromaticIndex)) hbs_low, hvd_eq,
    le_antisymm hsd_le (hvd_low.trans (cycleGraph 4).vdChromaticIndex_le_sdChromaticIndex)⟩

end Witnesses

end SimpleGraph
