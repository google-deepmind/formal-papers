module

public import PaperLib.Combinatorics.CentralSet.CommutativeCSet
public import PaperLib.Combinatorics.CentralSet.JSetFilter

/-!
# Idempotent J-Ultrafilters from Combinatorial C Sets

This module establishes the tail-shift lemma for combinatorial $J$ sets and the forward
direction of the algebraic characterization of combinatorial $C$ sets, building on
`PaperLib.Combinatorics.CentralSet.JSetFilter` and
`PaperLib.Combinatorics.CentralSet.CommutativeCSet`:

1. **Tail-shift property (`Semigroup.isJSet_exists_tail_shift`)**: given a $J$ set $A \subseteq S$,
   $F \in \mathcal{P}_f(\mathbb{N}^+ \to S)$, and threshold $M \in \mathbb{N}$, there exist $m$,
   $a$, and $t \in \mathcal{J}_m$ with $M < t_1$ such that $x(m, a, t, f) \in A$ for all $f \in F$.
2. **Idempotent $J$-ultrafilters from $C$ sets
   (`Semigroup.exists_idempotent_mem_jSetUltrafilters_of_isCSet`)**: every combinatorial $C$ set in
   a nonempty semigroup $S$ belongs to an idempotent ultrafilter $p \in J(S)$, constructed by
   forming a closed compact subsemigroup $T \cap J(S)$ of chain-word tails and applying Ellis's
   theorem.
3. **Additive commutative corollary (`AddSemigroup.exists_isIdempotent_add_jSet_of_isCommCSet`)**:
   every `AddSemigroup.IsCommCSet` in a nonempty `AddCommSemigroup S` belongs to an additively
   idempotent ultrafilter $p + p = p$ whose sets all preimage to combinatorial $J$ sets.
4. **Concrete `[Nontrivial]` witnesses**: `Semigroup.exists_idempotent_jSet_Ici_three_pnat_add`
   and `AddSemigroup.exists_isIdempotent_add_jSet_Ici_three_pnat` on `{ n : ℕ+ | 3 ≤ (n : ℕ) }`.

## Main declarations

- `Semigroup.isJSet_exists_tail_shift`: shifted-$t$ combinatorial word extraction for $J$ sets.
- `Semigroup.exists_idempotent_mem_jSetUltrafilters_of_isCSet`: every $C$ set belongs to an
  idempotent ultrafilter in $J(S)$.
- `AddSemigroup.exists_isIdempotent_add_jSet_of_isCommCSet`: additive idempotent $J$-ultrafilter
  from `AddSemigroup.IsCommCSet`.
- `Semigroup.exists_idempotent_jSet_Ici_three_pnat_add`,
  `AddSemigroup.exists_isIdempotent_add_jSet_Ici_three_pnat`: concrete `[Nontrivial]` witnesses.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

open scoped PaperLib.UltrafilterSemigroup

namespace Semigroup

/-! ### 1. Tail-Shift for J Sets and Forward Construction of Idempotent J-Ultrafilters -/

section TailShiftAndForward

/-- **Tail-shift property for $J$ sets**: for any $J$ set $A \subseteq S$, nonempty finite family
`F : NonemptyFinset (ℕ+ → S)`, and threshold `M : ℕ`, there exist `m`, `a`, and `t` with
`M < (t.first : ℕ)` such that `combinatorialWord m a t f ∈ A` for every `f ∈ F`. -/
theorem isJSet_exists_tail_shift {S : Type*} [Semigroup S] {A : Set S}
    (hA : IsJSet A) (F : NonemptyFinset (ℕ+ → S)) (M : ℕ) :
    ∃ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : IncreasingTuple m),
      M < (t.first : ℕ) ∧ ∀ f ∈ (F : Finset (ℕ+ → S)), combinatorialWord m a t f ∈ A := by
  classical
  let shiftFn : (ℕ+ → S) → (ℕ+ → S) := fun f n ↦
    f ⟨(n : ℕ) + M, add_pos_of_pos_of_nonneg n.pos (Nat.zero_le M)⟩
  let F' : NonemptyFinset (ℕ+ → S) := F.image shiftFn
  obtain ⟨m, a, t', ht'⟩ := isJSet_iff.mp hA F'
  let t : IncreasingTuple m :=
    ⟨fun i ↦ ⟨(t' i : ℕ) + M, add_pos_of_pos_of_nonneg (t' i).pos (Nat.zero_le M)⟩,
      fun i j hij ↦ by
        change (t' i : ℕ) + M < (t' j : ℕ) + M
        have hlt : (t' i : ℕ) < (t' j : ℕ) := t'.strictMono hij
        omega⟩
  refine ⟨m, a, t, ?_, fun f hf ↦ ?_⟩
  · change M < (t' ⟨0, m.pos⟩ : ℕ) + M
    have hpos : 0 < (t' ⟨0, m.pos⟩ : ℕ) := (t' ⟨0, m.pos⟩).pos
    omega
  · have hmem := ht' (shiftFn f) (NonemptyFinset.mem_image.mpr ⟨f, hf, rfl⟩)
    rw [combinatorialWord_def]
    exact hmem

private inductive ChainWord {S : Type*} [Semigroup S]
    (m : NonemptyFinset (ℕ+ → S) → ℕ+)
    (α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S)
    (τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F))
    (F : NonemptyFinset (ℕ+ → S)) : NonemptyFinset (ℕ+ → S) → S → Prop
  | single (G : NonemptyFinset (ℕ+ → S)) (hFG : F ⊆ G) (f : ℕ+ → S)
      (hf : f ∈ (G : Finset (ℕ+ → S))) :
      ChainWord m α τ F G (combinatorialWord (m G) (α G) (τ G) f)
  | snoc (H G : NonemptyFinset (ℕ+ → S)) (hHG : (H : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)))
      (f : ℕ+ → S) (hf : f ∈ (G : Finset (ℕ+ → S))) (x : S)
      (hx : ChainWord m α τ F H x) :
      ChainWord m α τ F G (x * combinatorialWord (m G) (α G) (τ G) f)

private theorem chainWord_mono_left {S : Type*} [Semigroup S]
    {m : NonemptyFinset (ℕ+ → S) → ℕ+}
    {α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S}
    {τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F)}
    {F₁ F₂ H : NonemptyFinset (ℕ+ → S)} {x : S} (hF : F₁ ⊆ F₂)
    (hx : ChainWord m α τ F₂ H x) : ChainWord m α τ F₁ H x := by
  induction hx with
  | single G hFG f hf => exact ChainWord.single G (le_trans hF hFG) f hf
  | snoc M G hMG f hf y _ ih => exact ChainWord.snoc M G hMG f hf y ih

private theorem chainWord_concat {S : Type*} [Semigroup S]
    {m : NonemptyFinset (ℕ+ → S) → ℕ+}
    {α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S}
    {τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F)}
    {F H₁ H₂ K : NonemptyFinset (ℕ+ → S)} {x y : S}
    (hx : ChainWord m α τ F H₁ x) (hy : ChainWord m α τ H₂ K y)
    (hlink : (H₁ : Finset (ℕ+ → S)) ⊂ (H₂ : Finset (ℕ+ → S))) :
    ChainWord m α τ F K (x * y) := by
  induction hy with
  | single G hHG f hf =>
    exact ChainWord.snoc H₁ G (lt_of_lt_of_le hlink hHG) f hf x hx
  | snoc M G hMG f hf z _ ih =>
    rw [← mul_assoc]
    exact ChainWord.snoc M G hMG f hf (x * z) ih

private theorem chainWord_to_finProd {S : Type*} [Semigroup S]
    {m : NonemptyFinset (ℕ+ → S) → ℕ+}
    {α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S}
    {τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F)}
    {F H : NonemptyFinset (ℕ+ → S)} {x : S} (hx : ChainWord m α τ F H x) :
    ∃ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S))
      (f : Fin (k : ℕ) → (ℕ+ → S)),
      StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) ∧
      F ⊆ G ⟨0, k.pos⟩ ∧
      G ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩ = H ∧
      (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) ∧
      x = finProd k (fun i ↦ combinatorialWord (m (G i)) (α (G i)) (τ (G i)) (f i)) := by
  induction hx with
  | single G hFG f hf =>
    refine ⟨1, fun _ ↦ G, fun _ ↦ f, fun i j hij ↦ by
        exfalso; have := i.isLt.trans_eq PNat.one_coe
        have := j.isLt.trans_eq PNat.one_coe; have : (i : ℕ) < (j : ℕ) := hij; omega,
      hFG, rfl, fun _ ↦ hf, by rw [finProd_one]⟩
  | snoc H G hHG f hf x _ ih =>
    obtain ⟨k, Gseq, fseq, hstrict, hFG0, hlast, hfseq, rfl⟩ := ih
    refine ⟨k + 1, snocSeq Gseq G, snocSeq fseq f,
      snocSeq_strictMono k Gseq hstrict hlast hHG, ?_, snocSeq_last Gseq G,
      mem_snocSeq k Gseq G fseq f hfseq hf,
      finProd_snocSeq k Gseq G (fun A g ↦ combinatorialWord (m A) (α A) (τ A) g) fseq f⟩
    simpa only [snocSeq_zero] using hFG0

/-- Every combinatorial $C$ set $A \subseteq S$ in a nonempty semigroup $S$ belongs to an
idempotent ultrafilter $p \in J(S)$. -/
theorem exists_idempotent_mem_jSetUltrafilters_of_isCSet {S : Type*} [Semigroup S]
    [Nonempty S] {A : Set S} (hA : IsCSet A) :
    ∃ p ∈ jSetUltrafilters S, IsIdempotentElem p ∧ A ∈ p := by
  classical
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · obtain ⟨x₀⟩ := ‹Nonempty S›
    have hx₀ : x₀ ∈ A := by obtain ⟨y, hy⟩ := hA.nonempty; rwa [Subsingleton.elim x₀ y]
    refine ⟨pure x₀, ?_, ?_, Ultrafilter.mem_pure.mpr hx₀⟩
    · rw [mem_jSetUltrafilters_iff]
      intro B hBp
      exact (isJSet_univ (S := S)).mono fun x _ ↦ by
        rw [Subsingleton.elim x x₀]; exact Ultrafilter.mem_pure.mp hBp
    · rw [isIdempotentElem_iff, Ultrafilter.pure_mul_pure, Subsingleton.elim (x₀ * x₀) x₀]
  · obtain ⟨m, α, τ, _, hprod⟩ := isCSet_iff.mp hA
    let W : NonemptyFinset (ℕ+ → S) → Set S := fun F ↦
      { x : S | ∃ H : NonemptyFinset (ℕ+ → S), ChainWord m α τ F H x }
    have hW_sub : ∀ F, W F ⊆ A := by
      rintro F x ⟨H, hx⟩
      obtain ⟨k, G, f, hstrict, _, _, hf, rfl⟩ := chainWord_to_finProd hx
      exact hprod k G hstrict f hf
    have hW_mono : ∀ {F₁ F₂ : NonemptyFinset (ℕ+ → S)}, F₁ ⊆ F₂ → W F₂ ⊆ W F₁ :=
      fun hF₁₂ _ ⟨H, hx⟩ ↦ ⟨H, chainWord_mono_left hF₁₂ hx⟩
    have hW_jset : ∀ F, IsJSet (W F) := fun F ↦ isJSet_iff.mpr fun H ↦ by
      let G : NonemptyFinset (ℕ+ → S) := F ∪ H
      exact ⟨m G, α G, τ G, fun h hh ↦ ⟨G, ChainWord.single G Finset.subset_union_left h
        (Finset.subset_union_right hh)⟩⟩
    let ℬ : Set (Set S) := { B : Set S | ∃ F : NonemptyFinset (ℕ+ → S), W F ⊆ B }
    have hℬ_jset : ∀ B ∈ ℬ, IsJSet B := fun B ⟨F, hFB⟩ ↦ (hW_jset F).mono hFB
    have hℬ_inter : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ∩ B₂ ∈ ℬ := by
      rintro B₁ ⟨F₁, hF₁⟩ B₂ ⟨F₂, hF₂⟩
      refine ⟨F₁ ∪ F₂, fun x hx ↦ ⟨hF₁ (hW_mono Finset.subset_union_left hx),
        hF₂ (hW_mono Finset.subset_union_right hx)⟩⟩
    let T : Set (Ultrafilter S) := ⋂ F : NonemptyFinset (ℕ+ → S), { p : Ultrafilter S | W F ∈ p }
    have hT_nonempty : (T ∩ jSetUltrafilters S).Nonempty := by
      obtain ⟨p, hpJ, hℬp⟩ := exists_mem_jSetUltrafilters_of_inter_closed hℬ_jset hℬ_inter
      refine ⟨p, ?_, hpJ⟩
      rw [Set.mem_iInter]
      intro F
      exact hℬp ⟨F, Set.Subset.rfl⟩
    have hT_closed : IsClosed (T ∩ jSetUltrafilters S) :=
      (isClosed_iInter fun F ↦ ultrafilter_isClosed_basic (W F)).inter isClosed_jSetUltrafilters
    have hT_mul : ∀ ⦃p : Ultrafilter S⦄, p ∈ T ∩ jSetUltrafilters S →
        ∀ ⦃q : Ultrafilter S⦄, q ∈ T ∩ jSetUltrafilters S → p * q ∈ T ∩ jSetUltrafilters S := by
      intro p ⟨hpT, hpJ⟩ q ⟨hqT, _⟩
      refine ⟨?_, mul_mem_jSetUltrafilters_right hpJ q⟩
      rw [Set.mem_iInter] at hpT hqT ⊢
      intro F
      change W F ∈ p * q
      rw [Ultrafilter.mem_mul_iff_preimage]
      refine Filter.mem_of_superset (hpT F) ?_
      rintro x ⟨H, hx⟩
      have _ : Infinite (ℕ+ → S) := infinite_pnat_fun
      obtain ⟨h₀, hh₀⟩ := Infinite.exists_notMem_finset (H : Finset (ℕ+ → S))
      let H' : NonemptyFinset (ℕ+ → S) := H.insert h₀
      have hHH' : (H : Finset (ℕ+ → S)) ⊂ (H' : Finset (ℕ+ → S)) := Finset.ssubset_insert hh₀
      refine Filter.mem_of_superset (hqT H') ?_
      rintro y ⟨K, hy⟩
      exact ⟨K, chainWord_concat hx hy hHH'⟩
    have hT_sub : Ultrafilter.IsCompactSubsemigroup (T ∩ jSetUltrafilters S) :=
      Ultrafilter.isCompactSubsemigroup_iff.mpr
        ⟨hT_nonempty, hT_closed.isCompact, fun _ hp _ hq ↦ hT_mul hp hq⟩
    obtain ⟨p, ⟨hpT, hpJ⟩, hp_idem⟩ := hT_sub.exists_isIdempotentElem
    let s₀ : S := Classical.arbitrary S
    let F₀ : NonemptyFinset (ℕ+ → S) := NonemptyFinset.singleton (fun _ ↦ s₀)
    have hWF₀ : W F₀ ∈ p := Set.mem_iInter.mp hpT F₀
    exact ⟨p, hpJ, hp_idem, Filter.mem_of_superset hWF₀ (hW_sub F₀)⟩

end TailShiftAndForward

end Semigroup

namespace AddSemigroup

/-- Additive corollary of `Semigroup.exists_idempotent_mem_jSetUltrafilters_of_isCSet`: every
subset `A ⊆ S` satisfying `AddSemigroup.IsCommCSet` in a nonempty commutative additive semigroup
belongs to an additive idempotent `p + p = p` whose members all preimage to $J$ sets. -/
theorem exists_isIdempotent_add_jSet_of_isCommCSet {S : Type*} [AddCommSemigroup S] [Nonempty S]
    {A : Set S} (hA : IsCommCSet A) :
    ∃ p : Ultrafilter S, p + p = p ∧
      (∀ B ∈ p, Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' B : Set (Multiplicative S))) ∧
      A ∈ p := by
  have _ : Nonempty (Multiplicative S) := ‹Nonempty S›.map Multiplicative.ofAdd
  obtain ⟨q, hqJ, hq_idem, hAq⟩ :=
    Semigroup.exists_idempotent_mem_jSetUltrafilters_of_isCSet (isCommCSet_iff_isCSet.mp hA)
  refine ⟨(Ultrafilter.multiplicativeHomeomorph S).symm q, ?_, fun B hB ↦ ?_, hAq⟩
  · rw [← Ultrafilter.multiplicativeHomeomorph_symm_mul, hq_idem.eq]
  · exact (Semigroup.mem_jSetUltrafilters_iff.mp hqJ) (Multiplicative.toAdd ⁻¹' B) hB

end AddSemigroup

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

namespace Semigroup

/-- Concrete `[Nontrivial]` witness: `{ x : Multiplicative ℕ+ | 3 ≤ (x.toAdd : ℕ) }` belongs
to an idempotent ultrafilter in `jSetUltrafilters (Multiplicative ℕ+)`. -/
theorem exists_idempotent_jSet_Ici_three_pnat_add :
    ∃ p ∈ jSetUltrafilters (Multiplicative ℕ+),
      IsIdempotentElem p ∧ { x : Multiplicative ℕ+ | 3 ≤ (x.toAdd : ℕ) } ∈ p :=
  exists_idempotent_mem_jSetUltrafilters_of_isCSet isCSet_Ici_three_pnat_add

end Semigroup

namespace AddSemigroup

/-- Concrete `[Nontrivial]` additive witness: `{ n : ℕ+ | 3 ≤ (n : ℕ) }` belongs to an
additive idempotent ultrafilter `p + p = p` on `ℕ+` whose members preimage to $J$ sets. -/
theorem exists_isIdempotent_add_jSet_Ici_three_pnat :
    ∃ p : Ultrafilter ℕ+, p + p = p ∧
      (∀ B ∈ p, Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' B : Set (Multiplicative ℕ+))) ∧
      { n : ℕ+ | 3 ≤ (n : ℕ) } ∈ p :=
  exists_isIdempotent_add_jSet_of_isCommCSet
    (isCommCSet_iff_isCSet.mpr Semigroup.isCSet_Ici_three_pnat_add)

end AddSemigroup

end Witnesses

end
