module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TightSeparations

/-!
# Canonical Splitting-Star Tree Decompositions from Nested Tight Separations

Construction (under standard Lean axioms) converting any nonempty $\mathrm{Aut}(G)$-invariant
symmetric nested family
of tight separations of bounded order in a connected locally finite graph into a canonical tight
distinct tree decomposition whose oriented edge-separations are precisely that family.

## Main declarations

* `SimpleGraph.exists_canonicalTreeDecomposition_of_nested_tight`
-/

@[expose] public section

namespace SimpleGraph

universe u

section SplittingStarTree

variable {V : Type u}

private structure IsTreeNode (𝒩 : Set (Set V × Set V)) (O : Set (Set V × Set V)) : Prop where
  subset : O ⊆ 𝒩
  mem_iff : ∀ s ∈ 𝒩, s ∈ O ↔ s.swap ∉ O
  downward : ∀ ⦃s t : Set V × Set V⦄, s ∈ 𝒩 → t ∈ O → TSepLe s t → s ∈ O
  no_asc : ¬ ∃ f : ℕ → Set V × Set V,
    (∀ n, f n ∈ O) ∧ ∀ n, TSepLe (f n) (f (n + 1)) ∧ f n ≠ f (n + 1)

private def starNode (𝒩 : Set (Set V × Set V)) (s : Set V × Set V) : Set (Set V × Set V) :=
  {t ∈ 𝒩 | TSepLe t s ∨ (TSepLe t s.swap ∧ t ≠ s.swap)}

private lemma sepLe_strict_mono_inj {f : ℕ → Set V × Set V}
    (hf : ∀ n, TSepLe (f n) (f (n + 1)) ∧ f n ≠ f (n + 1)) : Function.Injective f := by
  have hlt : ∀ {m n : ℕ}, m < n → TSepLe (f m) (f n) ∧ f m ≠ f n := by
    intro m n hmn
    induction hmn with
    | refl => exact hf m
    | @step k _ ih =>
      refine ⟨ih.1.trans (hf k).1, fun heq ↦ ih.2 (TSepLe.antisymm ih.1 (heq ▸ (hf k).1))⟩
  intro m n heq
  rcases lt_trichotomy m n with h | rfl | h
  · exact ((hlt h).2 heq).elim
  · rfl
  · exact ((hlt h).2 heq.symm).elim

private lemma finite_of_chain_no_asc_desc {D : Set (Set V × Set V)}
    (hchain : ∀ ⦃s t : Set V × Set V⦄, s ∈ D → t ∈ D → TSepLe s t ∨ TSepLe t s)
    (hno_asc : ¬ ∃ f : ℕ → Set V × Set V, (∀ n, f n ∈ D) ∧
      ∀ n, TSepLe (f n) (f (n + 1)) ∧ f n ≠ f (n + 1))
    (hno_desc : ¬ ∃ f : ℕ → Set V × Set V, (∀ n, f n ∈ D) ∧
      ∀ n, TSepLe (f (n + 1)) (f n) ∧ f (n + 1) ≠ f n) : D.Finite := by
  classical
  by_contra hinf
  have hwf : ∀ S : Set (Set V × Set V), S ⊆ D → S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, TSepLe m x := by
    intro S hSD hSne
    by_contra hno
    push Not at hno
    have hstep : ∀ x : S, ∃ y : S, TSepLe y.val x.val ∧ y.val ≠ x.val := fun x ↦ by
      obtain ⟨y, hyS, hnot⟩ := hno x.val x.property
      exact ⟨⟨y, hyS⟩, (hchain (hSD x.property) (hSD hyS)).resolve_left hnot,
        fun heq ↦ hnot (heq ▸ TSepLe.refl x.val)⟩
    let step (x : S) : S := (hstep x).choose
    let g : ℕ → S := Nat.rec ⟨hSne.some, hSne.some_mem⟩ fun _ x ↦ step x
    exact hno_desc ⟨fun n ↦ (g n).val, fun n ↦ hSD (g n).property, fun n ↦ (hstep
        (g n)).choose_spec⟩
  let P (L : List (Set V × Set V)) : Prop :=
    (∀ x ∈ L, x ∈ D) ∧ ∀ x ∈ D, x ∉ L → ∀ y ∈ L, TSepLe y x
  let nextOf (L : {L : List (Set V × Set V) // P L}) :
      {m : Set V × Set V // m ∈ D ∧ m ∉ L.val ∧ ∀ x ∈ D, x ∉ L.val → TSepLe m x} := by
    have hne : (D \ {x | x ∈ L.val}).Nonempty :=
      (Set.Infinite.sdiff hinf (List.finite_toSet L.val)).nonempty
    have hex := hwf (D \ {x | x ∈ L.val}) Set.sdiff_subset hne
    exact ⟨hex.choose, hex.choose_spec.1.1, hex.choose_spec.1.2,
      fun x hxD hxL ↦ hex.choose_spec.2 x ⟨hxD, hxL⟩⟩
  let stepL (L : {L : List (Set V × Set V) // P L}) : {L : List (Set V × Set V) // P L} := by
    refine ⟨L.val ++ [(nextOf L).val], fun x hx ↦ ?_, fun x hxD hxnot y hy ↦ ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact L.property.1 x h
      · exact (List.mem_singleton.mp h) ▸ (nextOf L).property.1
    · have hxnotL : x ∉ L.val := fun h ↦ hxnot (List.mem_append_left _ h)
      rcases List.mem_append.mp hy with hyL | hym
      · exact L.property.2 x hxD hxnotL y hyL
      · rw [List.mem_singleton.mp hym]; exact (nextOf L).property.2.2 x hxD hxnotL
  let seq : ℕ → {L : List (Set V × Set V) // P L} :=
    Nat.rec ⟨[], fun _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h⟩ fun _ L ↦ stepL L
  let f (n : ℕ) : Set V × Set V := (nextOf (seq n)).val
  refine hno_asc ⟨f, fun n ↦ (nextOf (seq n)).property.1, fun n ↦ ?_⟩
  have hfn_in : f n ∈ (seq (n + 1)).val := List.mem_append_right _ (List.mem_singleton_self _)
  have hfn1_D : f (n + 1) ∈ D := (nextOf (seq (n + 1))).property.1
  have hfn1_not : f (n + 1) ∉ (seq (n + 1)).val := (nextOf (seq (n + 1))).property.2.1
  exact ⟨(seq (n + 1)).property.2 (f (n + 1)) hfn1_D hfn1_not (f n) hfn_in,
    fun heq ↦ hfn1_not (heq ▸ hfn_in)⟩

/-- Every nonempty $\mathrm{Aut}(G)$-invariant symmetric nested family `𝒩` of tight separations of
order `< k` in a connected locally finite graph `G` yields a canonical tight distinct tree
decomposition whose oriented edge-separations are precisely `𝒩`. -/
theorem exists_canonicalTreeDecomposition_of_nested_tight {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {k : ℕ} {𝒩 : Set (Set V × Set V)}
    (h𝒩_ne : 𝒩.Nonempty)
    (h𝒩_symm : ∀ ⦃s⦄, s ∈ 𝒩 → s.swap ∈ 𝒩)
    (h𝒩_tight : ∀ ⦃s⦄, s ∈ 𝒩 → G.IsTightSeparation s.1 s.2)
    (h𝒩_ord : ∀ ⦃s⦄, s ∈ 𝒩 → (s.1 ∩ s.2).encard < k)
    (h𝒩_nest : ∀ ⦃s t⦄, s ∈ 𝒩 → t ∈ 𝒩 → TSepNested s t)
    (h𝒩_aut : ∀ (g : G ≃g G) ⦃s⦄, s ∈ 𝒩 → sepMap g s ∈ 𝒩) :
    ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
      G.IsCanonicalTreeDecomposition T X ∧
      G.HasTightEdgeSeparations T X ∧
      HasDistinctEdgeSeparations T X ∧
      (∀ ⦃a c : I⦄, T.Adj a c → edgeSep T X a c ∈ 𝒩) ∧
      (∀ s ∈ 𝒩, ∃ a c : I, T.Adj a c ∧ edgeSep T X a c = s) := by
  classical
  let I : Type u := {O : Set (Set V × Set V) // IsTreeNode 𝒩 O}
  let T : SimpleGraph I :=
    { Adj O₁ O₂ := ∃ s ∈ O₁.val, O₂.val = (O₁.val \ {s}) ∪ {s.swap}
      symm := ⟨fun O₁ O₂ ⟨s, hs₁, hO₂⟩ ↦ by
        have hs𝒩 : s ∈ 𝒩 := O₁.property.subset hs₁
        have hswap_not : s.swap ∉ O₁.val := (O₁.property.mem_iff s hs𝒩).mp hs₁
        refine ⟨s.swap, hO₂ ▸ Or.inr rfl, ?_⟩
        rw [hO₂]; ext t
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Prod.swap_swap]
        constructor
        · intro ht
          by_cases hts : t = s
          · exact .inr hts
          · exact .inl ⟨.inl ⟨ht, hts⟩, fun h ↦ hswap_not (h ▸ ht)⟩
        · rintro (⟨h1 | rfl, ht⟩ | rfl)
          · exact h1.1
          · exact (ht rfl).elim
          · exact hs₁⟩
      loopless := ⟨fun O ⟨s, hs, heq⟩ ↦ by
        have hswap : s.swap ∈ O.val := heq ▸ Or.inr rfl
        exact ((O.property.mem_iff s (O.property.subset hs)).mp hs) hswap⟩ }
  have hstar_node : ∀ ⦃s : Set V × Set V⦄, s ∈ 𝒩 → IsTreeNode 𝒩 (starNode 𝒩 s) := fun {s} hs ↦ by
    have hns : ¬ TSepLe s s.swap := (h𝒩_tight hs).not_le_swap
    have hns' : ¬ TSepLe s.swap s := (h𝒩_tight (h𝒩_symm hs)).not_le_swap
    refine ⟨fun _ h ↦ h.1, fun t ht ↦ ?_, fun r t hr ht hrt ↦ ?_, ?_⟩
    · constructor
      · rintro ⟨-, h1 | ⟨h2, hne⟩⟩ ⟨-, h3 | ⟨h4, hne'⟩⟩
        · exact hns' (h3.swap.trans h1)
        · exact hne' (TSepLe.antisymm h4 h1.swap)
        · exact hne (TSepLe.antisymm h2 h3.swap)
        · exact hns (h4.swap.trans h2)
      · intro hnot
        refine ⟨ht, ?_⟩
        rcases h𝒩_nest ht hs with h | h | h | h
        · exact .inl h
        · by_cases heq : t = s.swap
          · exact (hnot ⟨h𝒩_symm ht, .inl (by rw [heq, Prod.swap_swap])⟩).elim
          · exact .inr ⟨h, heq⟩
        · exact (hnot ⟨h𝒩_symm ht, .inl h⟩).elim
        · by_cases heq : t = s
          · exact .inl (heq ▸ TSepLe.refl s)
          · exact (hnot ⟨h𝒩_symm ht, .inr ⟨h,
              fun h' ↦ heq (by simpa using congrArg Prod.swap h')⟩⟩).elim
    · refine ⟨hr, ?_⟩
      rcases ht.2 with h1 | ⟨h2, hne⟩
      · exact .inl (hrt.trans h1)
      · exact .inr ⟨hrt.trans h2, fun heq ↦ hne (TSepLe.antisymm h2 (heq ▸ hrt))⟩
    · rintro ⟨f, hf, hmono⟩
      have hinj : Function.Injective f := sepLe_strict_mono_inj hmono
      have hge0 : ∀ n : ℕ, TSepLe (f 0) (f n) :=
        Nat.rec (TSepLe.refl _) fun n ih ↦ ih.trans (hmono n).1
      have hbd : ∀ u ∈ 𝒩, ¬ Set.Infinite {n : ℕ | TSepLe (f n) u} := fun u hu hinf ↦ by
        obtain ⟨a, ha1, -⟩ := (h𝒩_tight (hf 0).1).left_nonempty
        obtain ⟨b, hb1, -⟩ := (h𝒩_tight hu).right_nonempty
        have hfin := finite_isTightSeparation_of_mem_sides hconn k a b
        have hsub : f '' {n : ℕ | TSepLe (f n) u} ⊆
            {r | G.IsTightSeparation r.1 r.2 ∧ (r.1 ∩ r.2).encard < k ∧ a ∈ r.1 ∧ b ∈ r.2} := by
          rintro _ ⟨n, hn, rfl⟩
          exact ⟨h𝒩_tight (hf n).1, h𝒩_ord (hf n).1, (hge0 n).1 ha1, hn.2 hb1⟩
        exact (hinf.image hinj.injOn) (hfin.subset hsub)
      have hunion : (Set.univ : Set ℕ) ⊆ {n | TSepLe (f n) s} ∪ {n | TSepLe (f n) s.swap} :=
        fun n _ ↦ (hf n).2.imp id And.left
      rcases Set.infinite_union.mp (Set.infinite_univ.mono hunion) with h1 | h2
      · exact hbd s hs h1
      · exact hbd s.swap (h𝒩_symm hs) h2
  have hstar_flip : ∀ ⦃s : Set V × Set V⦄, s ∈ 𝒩 →
      starNode 𝒩 s.swap = (starNode 𝒩 s \ {s}) ∪ {s.swap} := by
    intro s hs
    have hns : ¬ TSepLe s s.swap := (h𝒩_tight hs).not_le_swap
    ext t
    simp only [starNode, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Prod.swap_swap]
    constructor
    · rintro ⟨ht, h1 | ⟨h2, hne'⟩⟩
      · by_cases hts : t = s.swap
        · exact .inr hts
        · exact .inl ⟨⟨ht, .inr ⟨h1, hts⟩⟩, fun h ↦ hns (h ▸ h1)⟩
      · exact .inl ⟨⟨ht, .inl h2⟩, hne'⟩
    · rintro (⟨⟨ht, h1 | ⟨h2, hne'⟩⟩, hts⟩ | rfl)
      · exact ⟨ht, .inr ⟨h1, hts⟩⟩
      · exact ⟨ht, .inl h2⟩
      · exact ⟨h𝒩_symm hs, .inl (.refl s.swap)⟩
  have hstar_adj : ∀ ⦃s : Set V × Set V⦄ (hs : s ∈ 𝒩),
      T.Adj ⟨starNode 𝒩 s, hstar_node hs⟩ ⟨starNode 𝒩 s.swap, hstar_node (h𝒩_symm hs)⟩ :=
    fun {s} hs ↦ ⟨s, ⟨hs, .inl (.refl s)⟩, hstar_flip hs⟩
  have hedge_unique : ∀ ⦃O₁ O₂ : I⦄ ⦃s : Set V × Set V⦄,
      s ∈ O₁.val → O₂.val = (O₁.val \ {s}) ∪ {s.swap} →
      O₁.val = starNode 𝒩 s ∧ O₂.val = starNode 𝒩 s.swap := by
    intro O₁ O₂ s hs₁ hO₂
    have hs𝒩 : s ∈ 𝒩 := O₁.property.subset hs₁
    have hmax : ∀ t ∈ O₁.val, TSepLe s t → t = s := fun t ht hst ↦ by
      by_contra hne
      have ht₂ : t ∈ O₂.val := hO₂ ▸ .inl ⟨ht, hne⟩
      have hs₂ : s ∈ O₂.val := O₂.property.downward hs𝒩 ht₂ hst
      exact ((O₂.property.mem_iff s hs𝒩).mp hs₂) (hO₂ ▸ .inr rfl)
    have hO₁_eq : O₁.val = starNode 𝒩 s := by
      ext t
      constructor
      · intro ht
        refine ⟨O₁.property.subset ht, ?_⟩
        rcases h𝒩_nest (O₁.property.subset ht) hs𝒩 with h | h | h | h
        · exact .inl h
        · exact .inr ⟨h, fun heq ↦ ((O₁.property.mem_iff s hs𝒩).mp hs₁) (heq ▸ ht)⟩
        · exact (((O₁.property.mem_iff t (O₁.property.subset ht)).mp ht)
            (O₁.property.downward (h𝒩_symm (O₁.property.subset ht)) hs₁ h)).elim
        · exact .inl ((hmax t ht (sepLe_swap_iff.mp h)) ▸ TSepLe.refl s)
      · rintro ⟨ht, h1 | ⟨h2, hne⟩⟩
        · exact O₁.property.downward ht hs₁ h1
        · by_contra hnot
          have hts : t.swap ∈ O₁.val :=
              (O₁.property.mem_iff t.swap (h𝒩_symm ht)).mpr (by simpa using hnot)
          have heq := hmax t.swap hts (sepLe_swap_right_iff.mp h2)
          exact hne (by simpa using congrArg Prod.swap heq)
    exact ⟨hO₁_eq, by rw [hO₂, hO₁_eq, ← hstar_flip hs𝒩]⟩
  have hdiff_chain : ∀ (A B : I) ⦃s t : Set V × Set V⦄, s ∈ A.val \ B.val → t ∈ A.val \ B.val →
      TSepLe s t ∨ TSepLe t s := by
    intro A B s t ⟨hs₁, hs₂⟩ ⟨ht₁, ht₂⟩
    have hs𝒩 := A.property.subset hs₁; have ht𝒩 := A.property.subset ht₁
    rcases h𝒩_nest hs𝒩 ht𝒩 with h | h | h | h
    · exact .inl h
    · have hs₂' : s.swap ∈ B.val :=
        (B.property.mem_iff s.swap (h𝒩_symm hs𝒩)).mpr (by simpa using hs₂)
      have ht₂' : t.swap ∈ B.val :=
          (B.property.mem_iff t.swap (h𝒩_symm ht𝒩)).mpr (by simpa using ht₂)
      exact (((B.property.mem_iff t ht𝒩).mp
        (B.property.downward ht𝒩 hs₂' (sepLe_swap_right_iff.mp h))) ht₂').elim
    · exact (((A.property.mem_iff s hs𝒩).mp hs₁) (A.property.downward (h𝒩_symm hs𝒩) ht₁ h)).elim
    · exact .inr (sepLe_swap_iff.mp h)
  have hT_conn : T.Connected := by
    refine (connected_iff _).mpr ⟨fun O₁ O₂ ↦ ?_,
      ⟨⟨starNode 𝒩 h𝒩_ne.some, hstar_node h𝒩_ne.some_mem⟩⟩⟩
    have hD_fin : (O₁.val \ O₂.val).Finite := by
      refine finite_of_chain_no_asc_desc (hdiff_chain O₁ O₂) ?_ ?_
      · rintro ⟨f, hf, hmono⟩; exact O₁.property.no_asc ⟨f, fun n ↦ (hf n).1, hmono⟩
      · rintro ⟨f, hf, hanti⟩
        refine O₂.property.no_asc ⟨fun n ↦ (f n).swap, fun n ↦ ?_, fun n ↦ ?_⟩
        · exact (O₂.property.mem_iff (f n).swap (h𝒩_symm (O₁.property.subset (hf n).1))).mpr
            (by simpa using (hf n).2)
        · exact ⟨(hanti n).1.swap, fun h ↦
            (hanti n).2 (by simpa using congrArg Prod.swap h.symm)⟩
    have hreach_ind : ∀ n : ℕ, ∀ A B : I, (A.val \ B.val).Finite → (A.val \ B.val).ncard = n →
        T.Reachable A B := by
      intro n
      induction n with
      | zero =>
        intro A B hfin hcard
        have hemp : A.val \ B.val = ∅ := (Set.ncard_eq_zero hfin).mp hcard
        have hsub : A.val ⊆ B.val := Set.sdiff_eq_empty.mp hemp
        have heq : A = B := Subtype.ext (Set.Subset.antisymm hsub fun s hsB ↦ by
          by_contra hsA
          have hs𝒩 := B.property.subset hsB
          have hswA : s.swap ∈ A.val :=
              (A.property.mem_iff s.swap (h𝒩_symm hs𝒩)).mpr (by simpa using hsA)
          exact ((B.property.mem_iff s hs𝒩).mp hsB) (hsub hswA))
        exact heq ▸ .refl A
      | succ n ih =>
        intro A B hfin hcard
        have hne : (A.val \ B.val).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at hcard
          omega
        have hex_max : ∀ F : Finset (Set V × Set V), F.Nonempty → (↑F : Set _) ⊆ A.val \ B.val →
            ∃ m ∈ F, ∀ x ∈ F, TSepLe x m := by
          intro F; induction F using Finset.induction_on with
          | empty => intro h; exact (Finset.not_nonempty_empty h).elim
          | @insert a F _ ihF =>
            intro _ hsub
            rcases F.eq_empty_or_nonempty with rfl | hFne
            · exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦
                (Finset.mem_singleton.mp hx) ▸ TSepLe.refl a⟩
            · obtain ⟨m, hmF, hm⟩ := ihF hFne (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx))
              rcases hdiff_chain A B (hsub (Finset.mem_insert_self a F))
                (hsub (Finset.mem_insert_of_mem hmF)) with ham | hma
              · exact ⟨m, Finset.mem_insert_of_mem hmF, fun x hx ↦
                  (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ham) (hm x)⟩
              · exact ⟨a, Finset.mem_insert_self a F, fun x hx ↦
                  (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ TSepLe.refl a)
                    (fun hxF ↦ (hm x hxF).trans hma)⟩
        obtain ⟨s, hsF, hs_max⟩ := hex_max hfin.toFinset (hfin.toFinset_nonempty.mpr hne)
          (by rw [hfin.coe_toFinset])
        have hsD : s ∈ A.val \ B.val := hfin.mem_toFinset.mp hsF
        have hs𝒩 : s ∈ 𝒩 := A.property.subset hsD.1
        have hs_max_A : ∀ t ∈ A.val, TSepLe s t → t = s := fun t htA hst ↦ by
          by_contra hne_ts
          by_cases htB : t ∈ B.val
          · exact hsD.2 (B.property.downward hs𝒩 htB hst)
          · exact hne_ts (TSepLe.antisymm (hs_max t (hfin.mem_toFinset.mpr ⟨htA, htB⟩)) hst)
        let A'set : Set (Set V × Set V) := (A.val \ {s}) ∪ {s.swap}
        have hA'_node : IsTreeNode 𝒩 A'set := by
          refine ⟨fun t ht ↦ ht.elim (fun h ↦ A.property.subset h.1) (fun h ↦ h ▸ h𝒩_symm hs𝒩),
            fun t ht ↦ ?_, fun r t hr ht hrt ↦ ?_, ?_⟩
          · have hts_ne : s ≠ s.swap := (h𝒩_tight hs𝒩).ne_swap
            have hsw_not : s.swap ∉ A.val := (A.property.mem_iff s hs𝒩).mp hsD.1
            simp only [A'set, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
            by_cases hts : t = s
            · subst hts; simp [hts_ne, hsw_not]
            · by_cases htsw : t = s.swap
              · subst htsw; simp [hts_ne, hts_ne.symm, hsD.1]
              · have h1 : t.swap ≠ s := fun h ↦ htsw (by simpa using congrArg Prod.swap h)
                have h2 : t.swap ≠ s.swap := fun h ↦ hts (by simpa using congrArg Prod.swap h)
                simp only [hts, htsw, h1, h2, not_false_eq_true, and_true, or_false]
                exact A.property.mem_iff t ht
          · rcases ht with ⟨htA, hts⟩ | rfl
            · left; refine ⟨A.property.downward hr htA hrt, fun heq ↦ hts (hs_max_A t htA
                (heq ▸ hrt))⟩
            · by_cases hrsw : r = s.swap
              · exact .inr hrsw
              · left
                refine ⟨?_, fun heq ↦ (h𝒩_tight hs𝒩).not_le_swap (heq ▸ hrt)⟩
                by_contra hrnot
                have hrswA : r.swap ∈ A.val :=
                  (A.property.mem_iff r.swap (h𝒩_symm hr)).mpr (by simpa using hrnot)
                have heq := hs_max_A r.swap hrswA (sepLe_swap_right_iff.mp hrt)
                exact hrsw (by simpa using congrArg Prod.swap heq)
          · rintro ⟨f, hf, hmono⟩
            have hinj := sepLe_strict_mono_inj hmono
            by_cases hex : ∃ m : ℕ, f m = s.swap
            · obtain ⟨m, hm⟩ := hex
              refine A.property.no_asc ⟨fun j ↦ f (m + 1 + j), fun j ↦ ?_, fun j ↦ hmono (m +
                  1 + j)⟩
              rcases hf (m + 1 + j) with ⟨hA, -⟩ | hsw
              · exact hA
              · exact (by omega : m + 1 + j ≠ m) (hinj (hsw.trans hm.symm)) |>.elim
            · push Not at hex
              exact A.property.no_asc ⟨f, fun j ↦ (hf j).resolve_right (hex j) |>.1, hmono⟩
        let A' : I := ⟨A'set, hA'_node⟩
        have hadj : T.Adj A A' := ⟨s, hsD.1, rfl⟩
        have hdiff : A'.val \ B.val = (A.val \ B.val) \ {s} := by
          have hswB : s.swap ∈ B.val :=
              (B.property.mem_iff s.swap (h𝒩_symm hs𝒩)).mpr (by simpa using hsD.2)
          ext t; simp only [A', A'set, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨htA, hts⟩ | rfl, htB⟩
            · exact ⟨⟨htA, htB⟩, hts⟩
            · exact (htB hswB).elim
          · rintro ⟨⟨htA, htB⟩, hts⟩
            exact ⟨.inl ⟨htA, hts⟩, htB⟩
        have hcard' : (A'.val \ B.val).ncard = n := by
          rw [hdiff, Set.ncard_sdiff_singleton_of_mem hsD, hcard]; omega
        exact hadj.reachable.trans (ih A' B (hdiff ▸ hfin.subset Set.sdiff_subset) hcard')
    exact hreach_ind _ O₁ O₂ hD_fin rfl
  have hwalk_inv : ∀ ⦃a c x y : I⦄ ⦃s : Set V × Set V⦄ (hs : s ∈ a.val)
      (hc : c.val = (a.val \ {s}) ∪ {s.swap}) (p : T.Walk x y),
      s(a, c) ∉ p.edges → (s ∈ x.val ↔ s ∈ y.val) := by
    intro a c x y s hs hc p
    induction p with
    | nil => intro _; exact Iff.rfl
    | @cons u v w huv q ih =>
      intro hnot
      have hne_e : s(u, v) ≠ s(a, c) := fun h ↦ hnot (List.mem_cons_self .. |> (h ▸ ·))
      have hnot_q : s(a, c) ∉ q.edges := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      obtain ⟨t, ht_u, hv_eq⟩ := huv
      have hts : t ≠ s := fun h ↦ hne_e (by
        have h1 := hedge_unique hs hc
        have h2 := hedge_unique ht_u hv_eq
        rw [h] at h2
        have hu : u = a := Subtype.ext (h2.1.trans h1.1.symm)
        have hv : v = c := Subtype.ext (h2.2.trans h1.2.symm)
        rw [hu, hv])
      have htsw : t ≠ s.swap := fun h ↦ hne_e (by
        have h1 := hedge_unique hs hc
        have h2 := hedge_unique ht_u hv_eq
        rw [h, Prod.swap_swap] at h2
        have hu : u = c := Subtype.ext (h2.1.trans h1.2.symm)
        have hv : v = a := Subtype.ext (h2.2.trans h1.1.symm)
        rw [hu, hv, Sym2.eq_swap])
      have hstep : s ∈ u.val ↔ s ∈ v.val := by
        rw [hv_eq]; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        have h1 : s ≠ t := hts.symm
        have h2 : s ≠ t.swap := fun h ↦ htsw (by simpa using congrArg Prod.swap h.symm)
        simp [h1, h2]
      exact hstep.trans (ih hnot_q)
  have hT_acyclic : T.IsAcyclic := by
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w _ hvw q =>
      obtain ⟨s, hs_v, hw_eq⟩ := hvw
      have hnot_q : s(v, w) ∉ q.edges := (List.nodup_cons.mp hp.edges_nodup).1
      have hiff := hwalk_inv hs_v hw_eq q hnot_q
      have hs_w : s ∈ w.val := hiff.mpr hs_v
      have hsw_w : s.swap ∈ w.val := hw_eq ▸ .inr rfl
      exact ((w.property.mem_iff s (v.property.subset hs_v)).mp hs_w) hsw_w
  have hT_tree : T.IsTree := ⟨hT_conn, hT_acyclic⟩
  have htreeSide_eq : ∀ ⦃a c : I⦄ ⦃s : Set V × Set V⦄,
      s ∈ a.val → c.val = (a.val \ {s}) ∪ {s.swap} →
      treeSide T a c = {O : I | s ∈ O.val} ∧ treeSide T c a = {O : I | s.swap ∈ O.val} := by
    intro a c s hs hc
    have hac : T.Adj a c := ⟨s, hs, hc⟩
    have hL_sub : treeSide T a c ⊆ {O : I | s ∈ O.val} := by
      intro O hO
      obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hO
      exact (hwalk_inv hs hc p hp).mp hs
    have hR_sub : treeSide T c a ⊆ {O : I | s.swap ∈ O.val} := by
      intro O hO
      obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hO
      have hnot : s(a, c) ∉ p.edges := fun h ↦ hp (Sym2.eq_swap ▸ h)
      have hnot_s : s ∉ O.val := fun hsO ↦ by
        have hsc : s ∈ c.val := (hwalk_inv hs hc p hnot).mpr hsO
        exact ((c.property.mem_iff s (a.property.subset hs)).mp hsc) (hc ▸ .inr rfl)
      exact (O.property.mem_iff s.swap (h𝒩_symm (a.property.subset hs))).mpr (by simpa using hnot_s)
    refine ⟨Set.Subset.antisymm hL_sub fun O hO ↦ ?_, Set.Subset.antisymm hR_sub fun O hO ↦ ?_⟩
    · rcases (show O ∈ treeSide T a c ∪ treeSide T c a from
        hT_tree.treeSide_union_eq_univ hac ▸ Set.mem_univ O) with h1 | h2
      · exact h1
      · exact (((O.property.mem_iff s (a.property.subset hs)).mp hO) (hR_sub h2)).elim
    · rcases (show O ∈ treeSide T a c ∪ treeSide T c a from
        hT_tree.treeSide_union_eq_univ hac ▸ Set.mem_univ O) with h1 | h2
      · exact (((O.property.mem_iff s (a.property.subset hs)).mp (hL_sub h1)) hO).elim
      · exact h2
  let X : I → Set V := fun O ↦ ⋂ s ∈ O.val, s.2
  have hmem_star_of_inter : ∀ ⦃s : Set V × Set V⦄ (hs : s ∈ 𝒩) {v : V},
      v ∈ s.1 ∩ s.2 → v ∈ X ⟨starNode 𝒩 s, hstar_node hs⟩ := by
    intro s hs v hv
    simp only [X, Set.mem_iInter]
    rintro t ⟨-, h1 | ⟨h2, -⟩⟩
    · exact h1.2 hv.2
    · exact h2.2 hv.1
  have hcover_edge : ∀ {u v : V}, (u = v ∨ G.Adj u v) → ∃ O : I, u ∈ X O ∧ v ∈ X O := by
    intro u v huv
    by_cases hhit : ∃ s ∈ 𝒩, u ∈ s.1 ∩ s.2 ∧ v ∈ s.1 ∩ s.2
    · obtain ⟨s, hs, hu, hv⟩ := hhit
      exact ⟨⟨starNode 𝒩 s, hstar_node hs⟩, hmem_star_of_inter hs hu, hmem_star_of_inter hs hv⟩
    · push Not at hhit
      let P : Set (Set V × Set V) := {s ∈ 𝒩 | u ∈ s.2 ∧ v ∈ s.2}
      have hP_node : IsTreeNode 𝒩 P := by
        refine ⟨fun _ h ↦ h.1, fun s hs ↦ ?_,
          fun r t hr ht hrt ↦ ⟨hr, hrt.2 ht.2.1, hrt.2 ht.2.2⟩, ?_⟩
        · have hsep := (h𝒩_tight hs).1
          have hor : (u ∈ s.1 ∧ v ∈ s.1) ∨ (u ∈ s.2 ∧ v ∈ s.2) := by
            rcases huv with rfl | hadj
            · exact (hsep.mem_left_or_right u).imp (fun h ↦ ⟨h, h⟩) (fun h ↦ ⟨h, h⟩)
            · by_cases hu1 : u ∈ s.1 <;> by_cases hv1 : v ∈ s.1
              · exact .inl ⟨hu1, hv1⟩
              · have hv2 : v ∈ s.2 := (hsep.mem_left_or_right v).resolve_left hv1
                have hu2 : u ∈ s.2 := by
                  by_contra hu2; exact hsep.2 ⟨hu1, hu2⟩ ⟨hv2, hv1⟩ hadj
                exact .inr ⟨hu2, hv2⟩
              · have hu2 : u ∈ s.2 := (hsep.mem_left_or_right u).resolve_left hu1
                have hv2 : v ∈ s.2 := by
                  by_contra hv2; exact hsep.2 ⟨hv1, hv2⟩ ⟨hu2, hu1⟩ hadj.symm
                exact .inr ⟨hu2, hv2⟩
              · exact .inr ⟨(hsep.mem_left_or_right u).resolve_left hu1,
                  (hsep.mem_left_or_right v).resolve_left hv1⟩
          refine ⟨fun h2 h1 ↦ hhit s hs ⟨h1.2.1, h2.2.1⟩ ⟨h1.2.2, h2.2.2⟩,
            fun hnot ↦ ⟨hs, hor.resolve_left fun h1 ↦ hnot ⟨h𝒩_symm hs, h1⟩⟩⟩
        · rintro ⟨f, hf, hmono⟩
          have hinj := sepLe_strict_mono_inj hmono
          have hge0 : ∀ n : ℕ, TSepLe (f 0) (f n) :=
            Nat.rec (TSepLe.refl _) fun n ih ↦ ih.trans (hmono n).1
          obtain ⟨w, hw1, -⟩ := (h𝒩_tight (hf 0).1).left_nonempty
          have hfin := finite_isTightSeparation_of_mem_sides hconn k w u
          have hsub : Set.range f ⊆
              {r | G.IsTightSeparation r.1 r.2 ∧ (r.1 ∩ r.2).encard < k ∧ w ∈ r.1 ∧ u ∈ r.2} := by
            rintro _ ⟨n, rfl⟩
            exact ⟨h𝒩_tight (hf n).1, h𝒩_ord (hf n).1, (hge0 n).1 hw1, (hf n).2.1⟩
          exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)
      exact ⟨⟨P, hP_node⟩, Set.mem_iInter₂.mpr fun _ h ↦ h.2.1, Set.mem_iInter₂.mpr fun _ h ↦ h.2.2⟩
  have hTD : G.IsTreeDecomposition T X := by
    refine ⟨hT_tree, ?_, fun u v hadj ↦ hcover_edge (.inr hadj), fun v ↦ ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨O, hv, -⟩ := hcover_edge (.inl rfl); exact ⟨O, hv⟩
    · rw [hT_tree.preconnected_induce_iff_forall_isPath_subset]
      intro O₁ O₂ h₁ h₂ p hp O' hO'
      simp only [Set.mem_ofPred_eq, X, Set.mem_iInter] at h₁ h₂ ⊢
      intro s hsO'
      by_cases hs₁ : s ∈ O₁.val
      · exact h₁ s hs₁
      · by_cases hs₂ : s ∈ O₂.val
        · exact h₂ s hs₂
        · exfalso
          have hs𝒩 := O'.property.subset hsO'
          let a : I := ⟨starNode 𝒩 s, hstar_node hs𝒩⟩
          let c : I := ⟨starNode 𝒩 s.swap, hstar_node (h𝒩_symm hs𝒩)⟩
          have hts := htreeSide_eq (a := a) (c := c) (s := s) ⟨hs𝒩, .inl (.refl s)⟩ (hstar_flip hs𝒩)
          have hO₁c : O₁ ∈ treeSide T c a := by
            rw [hts.2]; exact (O₁.property.mem_iff s.swap (h𝒩_symm hs𝒩)).mpr (by simpa using hs₁)
          have hO₂c : O₂ ∈ treeSide T c a := by
            rw [hts.2]; exact (O₂.property.mem_iff s.swap (h𝒩_symm hs𝒩)).mpr (by simpa using hs₂)
          obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp (hO₁c.symm.trans hO₂c)
          have hqp : q.toPath.val = p :=
              (hT_tree.existsUnique_path O₁ O₂).unique q.toPath.property hp
          have hnot_p : s(a, c) ∉ p.edges := fun h ↦
            hq (Sym2.eq_swap ▸ Walk.edges_toPath_subset_edges q (hqp ▸ h))
          have hnot_take : s(a, c) ∉ (p.takeUntil O' hO').edges := fun h ↦
            hnot_p (Walk.edges_takeUntil_subset_edges p hO' h)
          have hO'c : O' ∈ treeSide T c a := hO₁c.trans
            (reachable_deleteEdges_iff_exists_walk.mpr ⟨p.takeUntil O' hO', fun h ↦
              hnot_take (Sym2.eq_swap ▸ h)⟩)
          have hswO' : s.swap ∈ O'.val := by rw [hts.2] at hO'c; exact hO'c
          exact ((O'.property.mem_iff s hs𝒩).mp hsO') hswO'
  have hedgeSep_eq : ∀ ⦃a c : I⦄ ⦃s : Set V × Set V⦄,
      s ∈ a.val → c.val = (a.val \ {s}) ∪ {s.swap} → edgeSep T X a c = s.swap := by
    intro a c s hs hc
    have hs𝒩 : s ∈ 𝒩 := a.property.subset hs
    have hts := htreeSide_eq hs hc
    have h1 : (edgeSep T X a c).1 = s.2 := by
      ext v
      simp only [edgeSep_fst, hts.1, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun ⟨O, hsO, hvO⟩ ↦ Set.mem_iInter₂.mp hvO s hsO, fun hvs2 ↦ ?_⟩
      by_cases hvs1 : v ∈ s.1
      · exact ⟨⟨starNode 𝒩 s, hstar_node hs𝒩⟩, ⟨hs𝒩, .inl (.refl s)⟩,
          hmem_star_of_inter hs𝒩 ⟨hvs1, hvs2⟩⟩
      · obtain ⟨O, hvO, -⟩ := hcover_edge (u := v) (v := v) (.inl rfl)
        refine ⟨O, ?_, hvO⟩
        by_contra hnot
        have hsw : s.swap ∈ O.val :=
            (O.property.mem_iff s.swap (h𝒩_symm hs𝒩)).mpr (by simpa using hnot)
        exact hvs1 (Set.mem_iInter₂.mp hvO s.swap hsw)
    have h2 : (edgeSep T X a c).2 = s.1 := by
      ext v
      simp only [edgeSep_snd, hts.2, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun ⟨O, hswO, hvO⟩ ↦ Set.mem_iInter₂.mp hvO s.swap hswO, fun hvs1 ↦ ?_⟩
      by_cases hvs2 : v ∈ s.2
      · exact ⟨⟨starNode 𝒩 s.swap, hstar_node (h𝒩_symm hs𝒩)⟩,
          ⟨h𝒩_symm hs𝒩, .inl (.refl s.swap)⟩,
          hmem_star_of_inter (h𝒩_symm hs𝒩) ⟨hvs2, hvs1⟩⟩
      · obtain ⟨O, hvO, -⟩ := hcover_edge (u := v) (v := v) (.inl rfl)
        refine ⟨O, ?_, hvO⟩
        by_contra hnot
        have hsO : s ∈ O.val := (O.property.mem_iff s hs𝒩).mpr hnot
        exact hvs2 (Set.mem_iInter₂.mp hvO s hsO)
    exact Prod.ext h1 h2
  have hact_node : ∀ (g : G ≃g G) (O : I), IsTreeNode 𝒩 (sepMap g '' O.val) := fun g O ↦ by
    refine ⟨?_, fun s hs ↦ ?_, fun r t hr ht hrt ↦ ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact h𝒩_aut g (O.property.subset hs)
    · have hpre : sepMap g.symm s ∈ 𝒩 := h𝒩_aut g.symm hs
      have hmem : ∀ u, u ∈ sepMap g '' O.val ↔ sepMap g.symm u ∈ O.val := fun u ↦
        ⟨fun ⟨t, ht, heq⟩ ↦ by rw [← heq, sepMap_symm_apply]; exact ht,
          fun h ↦ ⟨sepMap g.symm u, h, sepMap_apply_symm g u⟩⟩
      rw [hmem s, hmem s.swap, sepMap_swap]
      exact O.property.mem_iff (sepMap g.symm s) hpre
    · obtain ⟨t₀, ht₀, rfl⟩ := ht
      refine ⟨sepMap g.symm r, O.property.downward (h𝒩_aut g.symm hr) ht₀ ?_, sepMap_apply_symm g r⟩
      exact (sepMap_le_iff g).mp (by rwa [sepMap_apply_symm])
    · rintro ⟨f, hf, hmono⟩
      refine O.property.no_asc ⟨fun n ↦ sepMap g.symm (f n), fun n ↦ ?_, fun n ↦ ?_⟩
      · obtain ⟨t, ht, heq⟩ := hf n; dsimp only; rw [← heq, sepMap_symm_apply]; exact ht
      · exact ⟨(sepMap_le_iff g.symm).mpr (hmono n).1,
          fun h ↦ (hmono n).2 (sepMap_injective g.symm h)⟩
  let act : MulAction (G ≃g G) I :=
    { smul g O := ⟨sepMap g '' O.val, hact_node g O⟩
      one_smul O := Subtype.ext (by
        change sepMap (RelIso.refl G.Adj) '' O.val = O.val
        ext s; simp)
      mul_smul g₁ g₂ O := Subtype.ext (by
        change sepMap (g₂.trans g₁) '' O.val = sepMap g₁ '' (sepMap g₂ '' O.val)
        ext s; simp only [Set.mem_image]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨sepMap g₂ t, ⟨t, ht, rfl⟩, (sepMap_trans g₂ g₁ t).symm⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, sepMap_trans g₂ g₁ t⟩) }
  have hiso : T.IsIsometricAction (G ≃g G) := by
    let _ : MulAction (G ≃g G) I := act
    refine ⟨fun g {O₁ O₂} ↦ ⟨fun ⟨s, hs, heq⟩ ↦ ?_, fun ⟨s, hs, heq⟩ ↦ ?_⟩⟩
    · obtain ⟨s₀, hs₀, rfl⟩ := hs
      refine ⟨s₀, hs₀, ?_⟩
      have hinj := Set.image_injective.mpr (sepMap_injective g)
      apply hinj
      rw [Set.image_union, Set.image_sdiff (sepMap_injective g), Set.image_singleton,
        Set.image_singleton, sepMap_swap]
      exact heq
    · refine ⟨sepMap g s, ⟨s, hs, rfl⟩, ?_⟩
      change sepMap g '' O₂.val = ((sepMap g '' O₁.val) \ {sepMap g s}) ∪ {(sepMap g s).swap}
      rw [heq, Set.image_union, Set.image_sdiff (sepMap_injective g), Set.image_singleton,
        Set.image_singleton, sepMap_swap]
  have hbag : ∀ (g : G ≃g G) (O : I), X (act.smul g O) = g '' X O := fun g O ↦ by
    ext v
    have hmem_act : ∀ s, s ∈ (act.smul g O).val ↔ ∃ t ∈ O.val, sepMap g t = s := fun _ ↦ Iff.rfl
    simp only [X, Set.mem_iInter, Set.mem_image, hmem_act, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, sepMap_snd]
    constructor
    · intro hv
      refine ⟨g.symm v, fun s hs ↦ ?_, g.apply_symm_apply v⟩
      obtain ⟨w, hw, hgw⟩ := hv s hs
      rwa [← hgw, g.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩ s hs
      exact ⟨u, hu s hs, rfl⟩
  refine ⟨I, T, X, ⟨hTD, act, hiso, hbag⟩, ?_, ?_, ?_, ?_⟩
  · intro a c ⟨s, hs, hc⟩
    rw [hedgeSep_eq hs hc]; exact (h𝒩_tight (a.property.subset hs)).symm
  · intro a₁ c₁ a₂ c₂ ⟨s₁, hs₁, hc₁⟩ ⟨s₂, hs₂, hc₂⟩ heq
    rw [hedgeSep_eq hs₁ hc₁, hedgeSep_eq hs₂ hc₂] at heq
    have hs_eq : s₁ = s₂ := by simpa using congrArg Prod.swap heq
    subst hs_eq
    have hu₁ := hedge_unique hs₁ hc₁
    have hu₂ := hedge_unique hs₂ hc₂
    exact ⟨Subtype.ext (hu₁.1.trans hu₂.1.symm), Subtype.ext (hu₁.2.trans hu₂.2.symm)⟩
  · intro a c ⟨s, hs, hc⟩
    rw [hedgeSep_eq hs hc]; exact h𝒩_symm (a.property.subset hs)
  · intro s hs
    have hsw : s.swap ∈ 𝒩 := h𝒩_symm hs
    have hfl : starNode 𝒩 s = (starNode 𝒩 s.swap \ {s.swap}) ∪ {s.swap.swap} := by
      simpa [Prod.swap_swap] using hstar_flip hsw
    let a : I := ⟨starNode 𝒩 s.swap, hstar_node hsw⟩
    let c : I := ⟨starNode 𝒩 s, hstar_node hs⟩
    have hsa : s.swap ∈ a.val := ⟨hsw, .inl (.refl s.swap)⟩
    refine ⟨a, c, ⟨s.swap, hsa, hfl⟩, ?_⟩
    rw [hedgeSep_eq (a := a) (c := c) (s := s.swap) hsa hfl, Prod.swap_swap]

end SplittingStarTree

end SimpleGraph
