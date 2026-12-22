module

public import PaperLib.GroupTheory.RightAngledArtin.TraceMonoid

/-!
# Root Elements and Connected-Component Block Decomposition

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module defines
root elements (`IsRootElement`) in `Γ.RightAngledArtinGroup`, proves abelianization criteria and
invariance under inversion and conjugation, partitions the support of any element into connected
components of the complement graph `Γᶜ` (`complComponents_partition`), and establishes the
commuting root-block decomposition for cyclically reduced elements
(`blockDecomposition_of_isCyclicallyReduced`).

## Main declarations
- `SimpleGraph.RightAngledArtinGroup.IsRootElement`,
  `SimpleGraph.RightAngledArtinGroup.isRootElement_iff`,
  `SimpleGraph.RightAngledArtinGroup.IsRootElement.ne_one`,
  `SimpleGraph.RightAngledArtinGroup.IsRootElement.zpow_eq_one_or_neg_one`,
  `SimpleGraph.RightAngledArtinGroup.IsRootElement.inv`,
  `SimpleGraph.RightAngledArtinGroup.IsRootElement.conj`,
  `SimpleGraph.RightAngledArtinGroup.isRootElement_of_toFinsuppInt_eq_one_or_neg_one`,
  `SimpleGraph.RightAngledArtinGroup.isRootElement_raagGen`,
  `SimpleGraph.RightAngledArtinGroup.commute_of_support_adj`,
  `SimpleGraph.RightAngledArtinGroup.complComponents_partition`,
  `SimpleGraph.RightAngledArtinGroup.blockDecomposition_of_isCyclicallyReduced`

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section RootElements

variable {V : Type*}

/-- An element `g ∈ A(Γ)` is a **root element** if `g ≠ 1` and whenever `g = c ^ k` for some
`c ∈ A(Γ)` and `k : ℤ`, one has `|k| ≤ 1` (equivalently `k ∈ {-1, 1}`). -/
def IsRootElement (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) : Prop :=
  g ≠ 1 ∧ ∀ c : Γ.RightAngledArtinGroup, ∀ k : ℤ, g = c ^ k → |k| ≤ 1

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.IsRootElement`. -/
theorem isRootElement_iff {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup} :
    IsRootElement Γ g ↔ g ≠ 1 ∧ ∀ c : Γ.RightAngledArtinGroup, ∀ k : ℤ, g = c ^ k → |k| ≤ 1 :=
  Iff.rfl

/-- A root element is nontrivial. -/
theorem IsRootElement.ne_one {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsRootElement Γ g) : g ≠ 1 :=
  hg.1

/-- Any integer power `g = c ^ k` of a root element satisfies `k = 1 ∨ k = -1`. -/
theorem IsRootElement.zpow_eq_one_or_neg_one {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsRootElement Γ g) {c : Γ.RightAngledArtinGroup} {k : ℤ} (h : g = c ^ k) :
    k = 1 ∨ k = -1 := by
  rcases abs_le.mp (hg.2 c k h) with ⟨hge, hle⟩
  have hne : k ≠ 0 := fun h0 ↦ hg.1 (by simpa [h0] using h)
  omega

/-- The inverse of a root element is a root element. -/
theorem IsRootElement.inv {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsRootElement Γ g) : IsRootElement Γ g⁻¹ :=
  ⟨inv_ne_one.mpr hg.1, fun c k h ↦ by
    simpa [abs_neg] using hg.2 c (-k) (by rw [zpow_neg, ← h, inv_inv])⟩

/-- Any conjugate of a root element is a root element. -/
theorem IsRootElement.conj {Γ : SimpleGraph V} {g h : Γ.RightAngledArtinGroup}
    (hg : IsRootElement Γ g) : IsRootElement Γ (h⁻¹ * g * h) := by
  refine ⟨fun h1 ↦ hg.1 ?_, fun c k hc ↦ ?_⟩
  · have := congrArg (fun x ↦ h * x * h⁻¹) h1
    simpa [mul_assoc] using this
  · refine hg.2 (h * c * h⁻¹) k ?_
    rw [conj_zpow]
    have := congrArg (fun x ↦ h * x * h⁻¹) hc
    simpa [mul_assoc] using this

/-- Sufficient abelianization criterion for rootness: if `Γ.toFinsuppInt g` has coordinate `±1`
at some vertex `v`, then `g` is a root element. -/
theorem isRootElement_of_toFinsuppInt_eq_one_or_neg_one {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} {v : V}
    (hv : Multiplicative.toAdd (Γ.toFinsuppInt g) v = 1 ∨
      Multiplicative.toAdd (Γ.toFinsuppInt g) v = -1) :
    IsRootElement Γ g := by
  refine ⟨fun h1 ↦ by simp [h1] at hv, fun c k hc ↦ ?_⟩
  have hcoord := congrArg (fun x ↦ Multiplicative.toAdd (Γ.toFinsuppInt x) v) hc
  simp only [map_zpow, toAdd_zpow, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply] at hcoord
  have hdvd : k ∣ Multiplicative.toAdd (Γ.toFinsuppInt g) v :=
    ⟨Multiplicative.toAdd (Γ.toFinsuppInt c) v, hcoord⟩
  rcases hv with h1 | h1
  · rw [h1] at hdvd
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> simp
  · rw [h1] at hdvd
    have hdvd' : k ∣ (1 : ℤ) := Int.dvd_neg.mp hdvd
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd') with rfl | rfl <;> simp

/-- Every vertex generator `Γ.raagGen v` is a root element. -/
theorem isRootElement_raagGen (Γ : SimpleGraph V) (v : V) :
    IsRootElement Γ (Γ.raagGen v) :=
  isRootElement_of_toFinsuppInt_eq_one_or_neg_one (v := v) (Or.inl (by
    simp [SimpleGraph.toFinsuppInt_raagGen]))

end RootElements

section BlockDecomposition

variable {V : Type*}

/-- Elements whose supports are connected to each other by edges of `Γ` commute. -/
theorem commute_of_support_adj {Γ : SimpleGraph V} {g h : Γ.RightAngledArtinGroup}
    (hadj : ∀ u ∈ support g, ∀ v ∈ support h, Γ.Adj u v) : Commute g h := by
  obtain ⟨Wg, hWg, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  obtain ⟨Wh, hWh, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq h
  exact commute_evalSyllableWord_of_adj fun a ha b hb ↦ hadj a.1
    ((mem_support_evalSyllableWord_of_isReducedSyllableWord hWg).mpr ⟨a, ha, rfl⟩)
    b.1 ((mem_support_evalSyllableWord_of_isReducedSyllableWord hWh).mpr ⟨b, hb, rfl⟩)

/-- If `A ++ B` is cyclically `Γ`-reduced and every vertex of `A` is adjacent in `Γ` to every
vertex of `B`, then `A` is cyclically `Γ`-reduced. -/
theorem IsCyclicallyReducedSyllableWord.of_append_of_adj_left {Γ : SimpleGraph V}
    {A B : List (Syllable V)} (hAB : IsCyclicallyReducedSyllableWord Γ (A ++ B))
    (hadj : ∀ a ∈ A, ∀ b ∈ B, Γ.Adj a.1 b.1) :
    IsCyclicallyReducedSyllableWord Γ A := by
  rw [isCyclicallyReducedSyllableWord_iff] at hAB ⊢
  refine ⟨hAB.1.of_prefix ⟨B, rfl⟩, fun A' hsh a b N hA' hab ↦ ?_⟩
  have hsh₁ : SyllableShuffleEquiv Γ (A ++ B) (A' ++ B) := hsh.append_right B
  have hb_mem : b ∈ A := hsh.perm.mem_iff.mpr (hA' ▸ List.mem_cons_of_mem _ (by simp))
  have hsh₂ : SyllableShuffleEquiv Γ (b :: B) (B ++ [b]) := by
    simpa using SyllableShuffleEquiv.cons_append_of_adj b []
      (fun x hx ↦ hadj b hb_mem x hx)
  have hsh_full : SyllableShuffleEquiv Γ (A ++ B) (a :: (N ++ B ++ [b])) := by
    refine hsh₁.trans ?_
    rw [hA', List.append_assoc, List.cons_append]
    simpa [List.append_assoc] using (hsh₂.append_left N).cons a
  exact hAB.2 (a :: (N ++ B ++ [b])) hsh_full a b (N ++ B) rfl hab

/-- **Complement-Graph Component Partition**: for any `g ∈ A(Γ)`, the induced complement graph
`Γᶜ[supp(g)]` partitions `supp(g)` into finitely many nonempty pairwise disjoint subsets `C i`
(`i : Fin ℓ`), each connected in `Γᶜ`, with `Γ`-edges between every pair of distinct blocks. -/
theorem complComponents_partition (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) :
    ∃ (ℓ : ℕ) (C : Fin ℓ → Finset V),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ((Γᶜ).induce (C i : Set V)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (⋃ i : Fin ℓ, (C i : Set V)) = (support g : Set V) ∧
      (∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, Γ.Adj u v) := by
  classical
  let H := (Γᶜ).induce (support g : Set V)
  let compType := H.ConnectedComponent
  have : Finite compType := inferInstance
  let ℓ := Fintype.card compType
  let e' : compType ≃ Fin ℓ := Fintype.equivFin compType
  let C : Fin ℓ → Finset V := fun i ↦
    (support g).filter fun v ↦ ∃ hv : v ∈ support g, H.connectedComponentMk ⟨v, hv⟩ = e'.symm i
  refine ⟨ℓ, C, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨⟨v, hv⟩, hcomp⟩ := (e'.symm i).exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, hcomp⟩⟩
  · intro i
    obtain ⟨⟨v₀, hv₀⟩, hcomp₀⟩ := (e'.symm i).exists_rep
    have hv₀C : v₀ ∈ C i := Finset.mem_filter.mpr ⟨hv₀, hv₀, hcomp₀⟩
    have : Nonempty (C i) := ⟨⟨v₀, hv₀C⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨_, hu_s', hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hw_s', hcw⟩ := Finset.mem_filter.mp hw
    have hreach : H.Reachable ⟨u, hu_s'⟩ ⟨w, hw_s'⟩ :=
      ConnectedComponent.exact (hcu.trans hcw.symm)
    obtain ⟨walk⟩ := hreach
    have hwalk_in : ∀ {x y : support g}, H.Walk x y → ∀ (hx : x.val ∈ C i) (hy : y.val ∈ C i),
        ((Γᶜ).induce (C i : Set V)).Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
      intro x y walk hx hy
      induction walk with
      | nil => exact .refl _
      | @cons a b c hadj rest ih =>
        have hbC : b.val ∈ C i := by
          obtain ⟨_, _, hca⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨b.property, b.property,
            (ConnectedComponent.sound hadj.reachable).symm.trans hca⟩
        have hadj' : ((Γᶜ).induce (C i : Set V)).Adj ⟨a.val, hx⟩ ⟨b.val, hbC⟩ := hadj
        exact hadj'.reachable.trans (ih hbC hy)
    exact hwalk_in walk hu hw
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨_, _, hci⟩ := Finset.mem_filter.mp hvi
    obtain ⟨_, _, hcj⟩ := Finset.mem_filter.mp hvj
    exact hij (e'.symm.injective (hci.symm.trans hcj))
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe]
    refine ⟨fun ⟨i, hv⟩ ↦ (Finset.mem_filter.mp hv).1, fun hvs ↦ ?_⟩
    exact ⟨e' (H.connectedComponentMk ⟨v, hvs⟩),
      Finset.mem_filter.mpr ⟨hvs, hvs, (e'.symm_apply_apply _).symm⟩⟩
  · intro i j hij u hui v hvj
    obtain ⟨_, hu_s', hcu⟩ := Finset.mem_filter.mp hui
    obtain ⟨_, hv_s', hcv⟩ := Finset.mem_filter.mp hvj
    have hne : u ≠ v := fun heq ↦ by
      subst heq; exact hij (e'.symm.injective (hcu.symm.trans hcv))
    by_contra hnadj
    have hadj : H.Adj ⟨u, hu_s'⟩ ⟨v, hv_s'⟩ := ⟨hne, hnadj⟩
    have hceq : H.connectedComponentMk ⟨u, hu_s'⟩ = H.connectedComponentMk ⟨v, hv_s'⟩ :=
      ConnectedComponent.sound hadj.reachable
    exact hij (e'.symm.injective (hcu.symm.trans (hceq.trans hcv)))

/-- Filtering a syllable word by pairwise `Γ`-adjacent boolean block predicates over a
duplicate-free list of block indices produces a shuffle-equivalent concatenation. -/
theorem SyllableShuffleEquiv.filter_list {Γ : SimpleGraph V} {ι : Type*}
    (P : ι → Syllable V → Bool)
    (hadj : ∀ i j, i ≠ j → ∀ s t, P i s = true → P j t = true → Γ.Adj s.1 t.1)
    (W : List (Syllable V)) :
    ∀ (L : List ι), L.Nodup →
      SyllableShuffleEquiv Γ
        (W.filter (fun s ↦ L.any (fun i ↦ P i s)))
        ((L.map (fun i ↦ W.filter (P i))).flatten)
  | [], _ => by simpa using SyllableShuffleEquiv.refl (Γ := Γ) []
  | i :: L', hnd => by
    obtain ⟨hi_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hsh := SyllableShuffleEquiv.filter_append (Γ := Γ) (P i)
      (W.filter (fun s ↦ (i :: L').any (fun j ↦ P j s)))
      fun s hs t ht hps hpt ↦ by
        obtain ⟨_, ht_any⟩ := List.mem_filter.mp ht
        rw [List.any_cons, Bool.or_eq_true] at ht_any
        rcases ht_any with hti | htL
        · simp [hti] at hpt
        · obtain ⟨j, hjL, htj⟩ := List.any_eq_true.mp htL
          exact hadj i j (fun heq ↦ hi_not (heq ▸ hjL)) s t hps htj
    have hfilt₁ : (W.filter (fun s ↦ (i :: L').any (fun j ↦ P j s))).filter (P i) =
        W.filter (P i) := by
      rw [List.filter_filter]
      congr 1; ext s
      cases h : P i s <;> simp [h]
    have hfilt₂ : (W.filter (fun s ↦ (i :: L').any (fun j ↦ P j s))).filter
        (fun s ↦ !P i s) =
        W.filter (fun s ↦ L'.any (fun j ↦ P j s)) := by
      rw [List.filter_filter]
      congr 1; ext s
      cases h : P i s
      · simp [h]
      · cases h' : L'.any (fun j ↦ P j s)
        · simp [h, h']
        · exfalso
          obtain ⟨j, hj, hsj⟩ := List.any_eq_true.mp h'
          have hji : j ≠ i := fun heq ↦ hi_not (heq ▸ hj)
          exact Γ.loopless.irrefl s.1 (hadj j i hji s s hsj h)
    rw [hfilt₁, hfilt₂] at hsh
    simp only [List.map_cons, List.flatten_cons]
    exact hsh.trans ((SyllableShuffleEquiv.filter_list P hadj W L' hnd').append_left _)

private lemma single_vertex_word_eq_raagGen_zpow {Γ : SimpleGraph V} {v : V}
    {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ W)
    (hne : W ≠ []) (hv : ∀ s ∈ W, s.1 = v) :
    ∃ m : ℤ, m ≠ 0 ∧ evalSyllableWord Γ W = Γ.raagGen v ^ m := by
  rcases W with _ | ⟨s, W'⟩
  · exact (hne rfl).elim
  · rcases W' with _ | ⟨t, W''⟩
    · have hsv : s.1 = v := hv s List.mem_cons_self
      exact ⟨s.2.val, s.2.property, by simp [evalSyllableWord_cons, hsv]⟩
    · exfalso
      rw [isReducedSyllableWord_iff] at hW
      have hs : s.1 = v := hv s List.mem_cons_self
      have ht : t.1 = v := hv t (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨k, hk0, hk1, _⟩ :=
        hW ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr (by decide)) (by simp [hs, ht])
      change 0 < k.val at hk0
      change k.val < 1 at hk1
      omega

/-- **Block Decomposition of Cyclically Reduced Elements**: every cyclically reduced element
`g ∈ A(Γ)` factors as a commuting product `∏ i, b i ^ t i` (`t i ≥ 1`) of cyclically reduced root
elements `b i` whose supports are the connected components of `Γᶜ[supp(g)]`. -/
theorem blockDecomposition_of_isCyclicallyReduced {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ g) :
    ∃ (ℓ : ℕ) (b : Fin ℓ → Γ.RightAngledArtinGroup) (t : Fin ℓ → ℕ),
      (∀ i, 1 ≤ t i) ∧
      (∀ i, IsCyclicallyReduced Γ (b i)) ∧
      (∀ i, IsRootElement Γ (b i)) ∧
      (∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j))) ∧
      (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support g : Set V) ∧
      (∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v) ∧
      (∀ i j, Commute (b i) (b j)) ∧
      g = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod := by
  classical
  obtain ⟨W, hW, rfl⟩ := isCyclicallyReduced_iff.mp hg
  obtain ⟨ℓ, C, hC_ne, hC_conn, hC_disj, hC_union, hC_adj⟩ :=
    complComponents_partition Γ (evalSyllableWord Γ W)
  let P : Fin ℓ → Syllable V → Bool := fun i s ↦ decide (s.1 ∈ C i)
  let Wb : Fin ℓ → List (Syllable V) := fun i ↦ W.filter (P i)
  let a : Fin ℓ → Γ.RightAngledArtinGroup := fun i ↦ evalSyllableWord Γ (Wb i)
  have hmem_C_of_supp : ∀ {v : V}, v ∈ support (evalSyllableWord Γ W) → ∃ i, v ∈ C i := by
    intro v hv
    have hv' : v ∈ (support (evalSyllableWord Γ W) : Set V) := hv
    rw [← hC_union, Set.mem_iUnion] at hv'
    exact hv'
  have hWb_cyc : ∀ i, IsCyclicallyReducedSyllableWord Γ (Wb i) := fun i ↦ by
    have hsh := SyllableShuffleEquiv.filter_append (Γ := Γ) (P i) W
      fun s hs t ht hps hpt ↦ by
        obtain ⟨j, htj⟩ := hmem_C_of_supp
          ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW.isReducedSyllableWord).mpr
            ⟨t, ht, rfl⟩)
        have hpt' : t.1 ∉ C i := by simpa [P] using hpt
        have hji : j ≠ i := fun heq ↦ hpt' (heq ▸ htj)
        exact hC_adj i j hji.symm s.1 (by simpa [P] using hps) t.1 htj
    exact ((hsh.isCyclicallyReducedSyllableWord_iff).mp hW).of_append_of_adj_left
      fun s hs t ht ↦ by
        obtain ⟨_, hps⟩ := List.mem_filter.mp hs
        obtain ⟨htW, hpt⟩ := List.mem_filter.mp ht
        obtain ⟨j, htj⟩ := hmem_C_of_supp
          ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW.isReducedSyllableWord).mpr
            ⟨t, htW, rfl⟩)
        have hpt' : t.1 ∉ C i := by simpa [P] using hpt
        have hji : j ≠ i := fun heq ↦ hpt' (heq ▸ htj)
        exact hC_adj i j hji.symm s.1 (by simpa [P] using hps) t.1 htj
  have ha_cyc : ∀ i, IsCyclicallyReduced Γ (a i) := fun i ↦
    isCyclicallyReduced_iff.mpr ⟨Wb i, hWb_cyc i, rfl⟩
  have ha_supp : ∀ i, support (a i) = C i := fun i ↦ by
    ext v
    rw [mem_support_evalSyllableWord_of_isReducedSyllableWord (hWb_cyc i).isReducedSyllableWord]
    refine ⟨fun ⟨s, hs, hsv⟩ ↦ hsv ▸ (by simpa [P] using (List.mem_filter.mp hs).2), fun hvC ↦ ?_⟩
    have hv_supp : v ∈ support (evalSyllableWord Γ W) := by
      change v ∈ (support (evalSyllableWord Γ W) : Set V)
      rw [← hC_union, Set.mem_iUnion]
      exact ⟨i, hvC⟩
    obtain ⟨s, hsW, hsv⟩ :=
      (mem_support_evalSyllableWord_of_isReducedSyllableWord hW.isReducedSyllableWord).mp hv_supp
    exact ⟨s, List.mem_filter.mpr ⟨hsW, by simpa [P, hsv] using hvC⟩, hsv⟩
  have ha_ne : ∀ i, a i ≠ 1 := fun i h1 ↦ by
    have hsupp := congrArg support h1
    rw [ha_supp i, support_one] at hsupp
    exact (hC_ne i).ne_empty hsupp
  have hsh_all : SyllableShuffleEquiv Γ W ((List.finRange ℓ).map Wb).flatten := by
    have h0 := SyllableShuffleEquiv.filter_list P
      (fun i j hij s t hsi htj ↦ hC_adj i j hij s.1 (by simpa [P] using hsi) t.1
        (by simpa [P] using htj))
      W (List.finRange ℓ) (List.nodup_finRange ℓ)
    have hW_filt : W.filter (fun s ↦ (List.finRange ℓ).any (fun i ↦ P i s)) = W := by
      rw [List.filter_eq_self]
      intro s hs
      obtain ⟨i, hi⟩ := hmem_C_of_supp
        ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW.isReducedSyllableWord).mpr
          ⟨s, hs, rfl⟩)
      exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simpa [P] using hi⟩
    simpa [hW_filt] using h0
  have heval_prod : evalSyllableWord Γ W = ((List.finRange ℓ).map a).prod := by
    rw [hsh_all.evalSyllableWord_eq]
    have hmap : ∀ (L : List (Fin ℓ)),
        evalSyllableWord Γ (L.map Wb).flatten = (L.map a).prod := by
      intro L; induction L with
      | nil => simp
      | cons i L ih => simp [evalSyllableWord_append, ih, a]
    exact hmap (List.finRange ℓ)
  have hpow_le_len : ∀ (i : Fin ℓ), 2 ≤ (C i).card →
      ∀ (k : ℕ) (c : Γ.RightAngledArtinGroup), 1 ≤ k → a i = c ^ (k : ℤ) →
        k ≤ syllableLength (a i) := by
    intro i hcard k c hk hac
    obtain ⟨u, huc⟩ := exists_conj_isCyclicallyReduced Γ c
    let c₀ := u⁻¹ * c * u
    have hconj_a : u⁻¹ * a i * u = c₀ ^ (k : ℤ) := by
      rw [hac]
      simpa [c₀] using (conj_zpow (a := u⁻¹) (b := c) (i := (k : ℤ))).symm
    have hc₀k_cyc : IsCyclicallyReduced Γ (c₀ ^ (k : ℤ)) := huc.zpow (k : ℤ)
    have hconj : IsConj (a i) (c₀ ^ (k : ℤ)) :=
      isConj_iff.mpr ⟨u⁻¹, by simpa [mul_assoc] using hconj_a⟩
    have hsupp_eq : support (c₀ ^ (k : ℤ)) = C i := by
      rw [← ha_supp i]
      exact (IsCyclicallyReduced.support_eq_of_isConj (ha_cyc i) hc₀k_cyc hconj).symm
    have hsupp_c₀ : support c₀ = C i := by
      rwa [← huc.support_zpow (by omega : (k : ℤ) ≠ 0)]
    have hc₀_ne : c₀ ≠ 1 := fun h1 ↦ by
      have := hsupp_c₀; rw [h1, support_one] at this; exact (hC_ne i).ne_empty this.symm
    have hlen_c₀ : 1 ≤ syllableLength c₀ :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hc₀_ne (syllableLength_eq_zero_iff.mp h0))
    have hlen_pow : syllableLength (c₀ ^ k) = k * syllableLength c₀ :=
      huc.syllableLength_pow (hsupp_c₀ ▸ hC_conn i) (hsupp_c₀ ▸ hcard) hk
    have hlen_eq : syllableLength (a i) = syllableLength (c₀ ^ k) := by
      simpa using (ha_cyc i).syllableLength_eq_of_isConj hc₀k_cyc hconj
    rw [hlen_eq, hlen_pow]
    exact Nat.le_mul_of_pos_right k hlen_c₀
  have hex_block : ∀ i : Fin ℓ, ∃ (bi : Γ.RightAngledArtinGroup) (ti : ℕ),
      1 ≤ ti ∧ IsCyclicallyReduced Γ bi ∧ IsRootElement Γ bi ∧
      support bi = C i ∧ a i = bi ^ ti := by
    intro i
    by_cases hcard : (C i).card = 1
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      have hWb_ne : Wb i ≠ [] := fun h0 ↦ ha_ne i (by simp [a, h0])
      obtain ⟨m, hm0, hame⟩ := single_vertex_word_eq_raagGen_zpow
        (hWb_cyc i).isReducedSyllableWord hWb_ne fun s hs ↦ by
          have : s.1 ∈ C i := by simpa [P] using (List.mem_filter.mp hs).2
          simpa [hv] using this
      let ti : ℕ := m.natAbs
      let bi : Γ.RightAngledArtinGroup := if 0 < m then Γ.raagGen v else (Γ.raagGen v)⁻¹
      have hti : 1 ≤ ti := Int.natAbs_pos.mpr hm0
      have hbi_eq : a i = bi ^ ti := by
        dsimp only [a, bi, ti]
        rw [hame]
        split_ifs with hm
        · rw [← zpow_natCast, Int.natAbs_of_nonneg hm.le]
        · have hm_lt : m < 0 := lt_of_le_of_ne (not_lt.mp hm) hm0
          rw [inv_pow, ← zpow_natCast, ← zpow_neg,
            Int.ofNat_natAbs_of_nonpos hm_lt.le, neg_neg]
      have hbi_cyc : IsCyclicallyReduced Γ bi := by
        dsimp only [bi]
        split_ifs
        · simpa using isCyclicallyReduced_raagGen_zpow Γ v 1
        · simpa using isCyclicallyReduced_raagGen_zpow Γ v (-1)
      have hbi_root : IsRootElement Γ bi := by
        dsimp only [bi]
        split_ifs
        · exact isRootElement_raagGen Γ v
        · exact (isRootElement_raagGen Γ v).inv
      have hbi_supp : support bi = C i := by
        rw [hv]
        dsimp only [bi]
        split_ifs <;> simp
      exact ⟨bi, ti, hti, hbi_cyc, hbi_root, hbi_supp, hbi_eq⟩
    · have hcard2 : 2 ≤ (C i).card := by
        have := Finset.card_pos.mpr (hC_ne i)
        omega
      let Q : ℕ → Prop := fun k ↦ 1 ≤ k ∧ ∃ c : Γ.RightAngledArtinGroup, a i = c ^ (k : ℤ)
      have hQ1 : Q 1 := ⟨le_rfl, a i, by simp⟩
      let ti := Nat.findGreatest Q (syllableLength (a i))
      have hQti : Q ti := Nat.findGreatest_spec (P := Q) (m := 1) (n := syllableLength (a i))
        (hpow_le_len i hcard2 1 (a i) le_rfl (by simp)) hQ1
      obtain ⟨hti1, bi, hbi_eq⟩ := hQti
      have hbi_cyc : IsCyclicallyReduced Γ bi :=
        IsCyclicallyReduced.of_zpow (hbi_eq ▸ ha_cyc i) (by omega)
      have hbi_supp : support bi = C i := by
        rw [← ha_supp i, hbi_eq, hbi_cyc.support_zpow (by omega : (ti : ℤ) ≠ 0)]
      have hbi_ne : bi ≠ 1 := fun h1 ↦ by
        have := hbi_supp; rw [h1, support_one] at this; exact (hC_ne i).ne_empty this.symm
      have hbi_root : IsRootElement Γ bi := by
        refine ⟨hbi_ne, fun c k hbc ↦ ?_⟩
        by_cases hk0 : k = 0
        · subst hk0; rw [zpow_zero] at hbc; exact (hbi_ne hbc).elim
        · let m := k.natAbs * ti
          have hm1 : 1 ≤ m := Nat.mul_pos (Int.natAbs_pos.mpr hk0) hti1
          let c' := c ^ k.sign
          have hcm : a i = c' ^ (m : ℤ) := by
            rw [hbi_eq, hbc, ← zpow_mul]
            change c ^ (k * (ti : ℤ)) = (c ^ k.sign) ^ ((k.natAbs * ti : ℕ) : ℤ)
            rw [← zpow_mul, Nat.cast_mul, ← mul_assoc, Int.sign_mul_natAbs]
          have hm_le : m ≤ syllableLength (a i) := hpow_le_len i hcard2 m c' hm1 hcm
          have hm_le_ti : m ≤ ti := Nat.le_findGreatest hm_le ⟨hm1, c', hcm⟩
          have hka : k.natAbs ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ k.natAbs := by omega
            have hmul : 2 * ti ≤ k.natAbs * ti := Nat.mul_le_mul_right ti h2
            change k.natAbs * ti ≤ ti at hm_le_ti
            omega
          rw [Int.abs_eq_natAbs]
          exact_mod_cast hka
      exact ⟨bi, ti, hti1, hbi_cyc, hbi_root, hbi_supp, by simpa using hbi_eq⟩
  choose b t ht hb_cyc hb_root hb_supp ha_eq using hex_block
  have hb_comm : ∀ i j, Commute (b i) (b j) := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    · exact commute_of_support_adj fun u hu v hv ↦
        hC_adj i j hij u (hb_supp i ▸ hu) v (hb_supp j ▸ hv)
  refine ⟨ℓ, b, t, ht, hb_cyc, hb_root, fun i ↦ (hb_supp i).symm ▸ hC_conn i,
    fun i j hij ↦ (hb_supp i).symm ▸ (hb_supp j).symm ▸ hC_disj i j hij,
    by simpa [hb_supp] using hC_union,
    fun i j hij u hu v hv ↦ hC_adj i j hij u (hb_supp i ▸ hu) v (hb_supp j ▸ hv),
    hb_comm, ?_⟩
  rw [heval_prod]
  congr 1
  exact List.map_congr_left fun i _ ↦ ha_eq i

end BlockDecomposition

end RightAngledArtinGroup

end SimpleGraph

end
