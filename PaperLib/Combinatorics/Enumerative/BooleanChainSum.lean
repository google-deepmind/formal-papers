module

public import PaperLib.Order.MobiusInversion.MaximalChainBound

/-!
# Alternating Sums over Subset Chains in Finite Boolean Lattices

Subset chains in the finite Boolean lattice (`Finset α` ordered by `· ⊆ ·`), computable endpoints
and incremental block decompositions, the ordered-partition bijection, interval translation and
pivot-splitting equivalences, and alternating chain-sum identities over any `[Ring R]`:
1. $\sum_{C \in \mathcal{C}_{x_0}(S)} (-1)^{|C|} = -1$ if $S = \{x_0\}$ else $0$.
2. $\sum_{C \in \mathcal{C}_{[A, B]}} (-1)^{|C|} = -(-1)^{|B \setminus A|}$ for $A \subseteq B$.
3. $\sum_{C \in \mathcal{C}_{[A, B]},\, F \subseteq C} (-1)^{|C|} = -(-1)^{|B \setminus A|}$,
   and for nonempty chain $F \subseteq [\{x_0\}, S]$,
   $\sum_{C \in \mathcal{C}_{x_0}(S),\, F \subseteq C} (-1)^{|C|} = (-1)^{|S|}$ if
   $\min(F) = \{x_0\}$ else $0$.
-/

public section

open Finset

namespace BooleanChain

section OrderHelpers
variable {α : Type*}

/-- On a finite family of finite sets, `IsChain (· ⊆ ·)` is equivalent to `IsChain (· < ·)`. -/
theorem isChain_subset_iff_lt {C : Finset (Finset α)} :
    IsChain (· ⊆ ·) (C : Set (Finset α)) ↔ IsChain (· < ·) (C : Set (Finset α)) :=
  ⟨fun h _ hX _ hY hne ↦ (h hX hY hne).elim (fun s ↦ Or.inl (lt_of_le_of_ne s hne))
      fun s ↦ Or.inr (lt_of_le_of_ne s hne.symm),
    fun h _ hX _ hY hne ↦ (h hX hY hne).imp LT.lt.le LT.lt.le⟩

/-- On a subset chain `C`, inclusion is equivalent to weak inequality of cardinalities. -/
theorem subset_iff_card_le_of_isChain {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {X Y : Finset α} (hX : X ∈ C) (hY : Y ∈ C) :
    X ⊆ Y ↔ #X ≤ #Y := by
  classical
  refine ⟨card_le_card, fun hle ↦ if hne : X = Y then hne ▸ Subset.rfl else
    (hc hX hY hne).elim id fun h ↦ ?_⟩
  exact ((card_lt_card (lt_of_le_of_ne h (Ne.symm hne))).not_ge hle).elim

/-- On a subset chain `C`, strict inclusion is equivalent to strict cardinality inequality. -/
theorem ssubset_iff_card_lt_of_isChain {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {X Y : Finset α} (hX : X ∈ C) (hY : Y ∈ C) :
    X ⊂ Y ↔ #X < #Y :=
  ⟨card_lt_card, fun hlt ↦ lt_of_le_of_ne ((subset_iff_card_le_of_isChain hc hX hY).2 hlt.le)
    fun h ↦ by simp [h] at hlt⟩

private lemma neg_one_pow_of_pos {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) :
    (-1 : R) ^ n = -((-1 : R) ^ (n - 1)) := by
  conv_lhs => rw [← Nat.sub_add_cancel hn]
  rw [pow_succ, mul_neg_one]

private lemma sum_neg_one_pow_eq_neg_weight (R : Type*) [Ring R]
    {S : Finset (Finset (Finset α))} (hpos : ∀ C ∈ S, 0 < #C) :
    ∑ C ∈ S, (-1 : R) ^ #C = -(∑ C ∈ S, (-1 : R) ^ (#C - 1)) := by
  rw [← sum_neg_distrib]; exact sum_congr rfl fun C hC ↦ neg_one_pow_of_pos (hpos C hC)

private lemma sum_neg_one_pow_of_splitEquiv (R : Type*) [Ring R]
    {Sall SL SR : Finset (Finset (Finset α))}
    (e : {C // C ∈ Sall} ≃ {L // L ∈ SL} × {K // K ∈ SR})
    (hcard : ∀ p, #(e.symm p).val + 1 = #p.1.val + #p.2.val) :
    ∑ C ∈ Sall, (-1 : R) ^ #C = -((∑ L ∈ SL, (-1 : R) ^ #L) * (∑ K ∈ SR, (-1 : R) ^ #K)) := by
  rw [← sum_attach Sall, ← sum_attach SL, ← sum_attach SR, sum_mul_sum, ← sum_product',
    ← sum_neg_distrib]
  refine sum_nbij' (fun C ↦ e C) (fun p ↦ e.symm p)
    (fun _ _ ↦ mem_product.2 ⟨mem_attach _ _, mem_attach _ _⟩) (fun _ _ ↦ mem_attach _ _)
    (fun C _ ↦ e.symm_apply_apply C) (fun p _ ↦ e.apply_symm_apply p) fun C _ ↦ ?_
  have hc := hcard (e C); rw [e.symm_apply_apply] at hc
  rw [← pow_add, ← hc, pow_succ, mul_neg_one, neg_neg]

end OrderHelpers

section ChainFamilies
variable {α : Type*} [DecidableEq α]

/-- The finite set of all subset chains (including `∅`) contained in $[A, B]$. -/
@[expose] def chainsInIcc (A B : Finset α) : Finset (Finset (Finset α)) :=
  (Icc A B).powerset.filter fun C : Finset (Finset α) ↦ IsChain (· ⊆ ·) (C : Set (Finset α))

theorem chainsInIcc_def (A B : Finset α) : chainsInIcc A B = (Icc A B).powerset.filter
    fun C : Finset (Finset α) ↦ IsChain (· ⊆ ·) (C : Set (Finset α)) := rfl

@[simp, grind =] theorem mem_chainsInIcc {A B : Finset α} {C : Finset (Finset α)} :
    C ∈ chainsInIcc A B ↔ C ⊆ Icc A B ∧ IsChain (· ⊆ ·) (C : Set (Finset α)) := by
  rw [chainsInIcc_def, mem_filter, mem_powerset]

/-- The finite set of all endpoint-inclusive subset chains in $[A, B]$ containing $A$ and $B$. -/
@[expose] def chainsFromTo (A B : Finset α) : Finset (Finset (Finset α)) :=
  (Icc A B).powerset.filter fun C : Finset (Finset α) ↦
    IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ A ∈ C ∧ B ∈ C

theorem chainsFromTo_def (A B : Finset α) : chainsFromTo A B = (Icc A B).powerset.filter
    fun C : Finset (Finset α) ↦ IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ A ∈ C ∧ B ∈ C := rfl

/-- Exact identification of `chainsFromTo` with `PosetChain.strictChainFinsetsIcc`. -/
theorem chainsFromTo_eq_strictChainFinsetsIcc (A B : Finset α) :
    chainsFromTo A B = PosetChain.strictChainFinsetsIcc A B := by
  ext C; simp only [chainsFromTo_def, PosetChain.mem_strictChainFinsetsIcc, mem_filter,
    mem_powerset, isChain_subset_iff_lt]

@[simp, grind =] theorem mem_chainsFromTo {A B : Finset α} {C : Finset (Finset α)} :
    C ∈ chainsFromTo A B ↔
      (∀ X ∈ C, A ⊆ X ∧ X ⊆ B) ∧ IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ A ∈ C ∧ B ∈ C := by
  rw [chainsFromTo_def, mem_filter, mem_powerset, subset_iff]; simp only [mem_Icc]

theorem chainsFromTo_eq_empty_of_not_subset {A B : Finset α} (hAB : ¬ A ⊆ B) :
    chainsFromTo A B = ∅ := by
  rw [chainsFromTo_eq_strictChainFinsetsIcc]
  exact PosetChain.strictChainFinsetsIcc_eq_empty_of_not_le hAB

@[simp] theorem chainsFromTo_self (A : Finset α) : chainsFromTo A A = {{A}} := by
  rw [chainsFromTo_eq_strictChainFinsetsIcc, PosetChain.strictChainFinsetsIcc_self]

theorem card_pos_of_mem_chainsFromTo {A B : Finset α} {C : Finset (Finset α)}
    (hC : C ∈ chainsFromTo A B) : 0 < #C := card_pos.2 ⟨A, (mem_chainsFromTo.1 hC).2.2.1⟩

/-- Subset chains in $\mathcal{P}(S)$ with maximum $S$ containing $x_0$ in every member. -/
@[expose] def chainsWithMinMem (x₀ : α) (S : Finset α) : Finset (Finset (Finset α)) :=
  (Icc {x₀} S).powerset.filter fun C : Finset (Finset α) ↦
    IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ S ∈ C

theorem chainsWithMinMem_def (x₀ : α) (S : Finset α) :
    chainsWithMinMem x₀ S = (Icc {x₀} S).powerset.filter fun C : Finset (Finset α) ↦
      IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ S ∈ C := rfl

@[simp, grind =] theorem mem_chainsWithMinMem {x₀ : α} {S : Finset α} {C : Finset (Finset α)} :
    C ∈ chainsWithMinMem x₀ S ↔
      (∀ X ∈ C, x₀ ∈ X ∧ X ⊆ S) ∧ IsChain (· ⊆ ·) (C : Set (Finset α)) ∧ S ∈ C := by
  rw [chainsWithMinMem_def, mem_filter, mem_powerset, subset_iff]
  simp only [mem_Icc, singleton_subset_iff]

theorem chainsWithMinMem_eq_empty_of_notMem {x₀ : α} {S : Finset α} (hx : x₀ ∉ S) :
    chainsWithMinMem x₀ S = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hC ↦
    hx ((mem_chainsWithMinMem.1 hC).1 S (mem_chainsWithMinMem.1 hC).2.2).1

@[simp] theorem chainsWithMinMem_singleton (x₀ : α) : chainsWithMinMem x₀ {x₀} = {{{x₀}}} := by
  ext C; simp only [mem_chainsWithMinMem, mem_singleton]
  refine ⟨fun ⟨hsub, _, hmem⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun X hX ↦ ?_, by simp, mem_singleton_self _⟩⟩
  · ext X; simp only [mem_singleton]
    exact ⟨fun hX ↦ Subset.antisymm (hsub X hX).2 (singleton_subset_iff.2 (hsub X hX).1),
      (· ▸ hmem)⟩
  · rw [mem_singleton.1 hX]; exact ⟨mem_singleton_self x₀, Subset.rfl⟩

theorem card_pos_of_mem_chainsWithMinMem {x₀ : α} {S : Finset α} {C : Finset (Finset α)}
    (hC : C ∈ chainsWithMinMem x₀ S) : 0 < #C := card_pos.2 ⟨S, (mem_chainsWithMinMem.1 hC).2.2⟩

@[simp] theorem filter_singleton_mem_chainsWithMinMem (x₀ : α) (S : Finset α) :
    (chainsWithMinMem x₀ S).filter ({x₀} ∈ ·) = chainsFromTo {x₀} S := by
  ext C; simp only [mem_filter, mem_chainsWithMinMem, mem_chainsFromTo, singleton_subset_iff]; tauto

end ChainFamilies

/-! ### Endpoints, strictly-ascending enumeration, and block decomposition -/

section EndpointsAndBlocks
variable {α : Type*} [DecidableEq α]

/-- The minimum set (intersection) of a nonempty finite family `C` of finite sets. -/
@[expose] def chainMin (C : Finset (Finset α)) (hC : C.Nonempty) : Finset α := C.inf' hC id

theorem chainMin_def (C : Finset (Finset α)) (hC : C.Nonempty) : chainMin C hC = C.inf' hC id := rfl

/-- The maximum set (union) of a nonempty finite family `C` of finite sets. -/
@[expose] def chainMax (C : Finset (Finset α)) (hC : C.Nonempty) : Finset α := C.sup' hC id

theorem chainMax_def (C : Finset (Finset α)) (hC : C.Nonempty) : chainMax C hC = C.sup' hC id := rfl

@[simp] theorem chainMin_subset {C : Finset (Finset α)} (hC : C.Nonempty) {X : Finset α}
    (hX : X ∈ C) : chainMin C hC ⊆ X := Finset.inf'_le id hX

@[simp] theorem subset_chainMax {C : Finset (Finset α)} (hC : C.Nonempty) {X : Finset α}
    (hX : X ∈ C) : X ⊆ chainMax C hC := Finset.le_sup' id hX

@[simp] theorem mem_chainMin_iff {C : Finset (Finset α)} (hC : C.Nonempty) {a : α} :
    a ∈ chainMin C hC ↔ ∀ X ∈ C, a ∈ X := by
  simpa only [chainMin_def, singleton_subset_iff, id_eq] using Finset.le_inf'_iff hC id (a := {a})

@[simp] theorem mem_chainMax_iff {C : Finset (Finset α)} (hC : C.Nonempty) {a : α} :
    a ∈ chainMax C hC ↔ ∃ X ∈ C, a ∈ X := by
  rw [chainMax_def, Finset.sup'_eq_sup, Finset.sup_eq_biUnion, Finset.mem_biUnion]; simp

@[simp] theorem chainMin_singleton (A : Finset α) : chainMin {A} (singleton_nonempty A) = A := by
  rw [chainMin_def, inf'_singleton, id_eq]

@[simp] theorem chainMax_singleton (A : Finset α) : chainMax {A} (singleton_nonempty A) = A := by
  rw [chainMax_def, sup'_singleton, id_eq]

theorem chainMin_eq_of_mem {C : Finset (Finset α)} (hC : C.Nonempty) {m : Finset α}
    (hm : m ∈ C) (hle : ∀ X ∈ C, m ⊆ X) : chainMin C hC = m :=
  Subset.antisymm (chainMin_subset hC hm) ((Finset.le_inf'_iff hC id).2 hle)

theorem chainMax_eq_of_mem {C : Finset (Finset α)} (hC : C.Nonempty) {M : Finset α}
    (hM : M ∈ C) (hge : ∀ X ∈ C, X ⊆ M) : chainMax C hC = M :=
  Subset.antisymm ((Finset.sup'_le_iff hC id).2 hge) (subset_chainMax hC hM)

/-- For a nonempty subset chain `C`, `chainMin C hC` belongs to `C`. -/
theorem chainMin_mem {C : Finset (Finset α)} (hC : C.Nonempty)
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : chainMin C hC ∈ C := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image C card hC
  rwa [chainMin_eq_of_mem hC hm fun X hX ↦ (subset_iff_card_le_of_isChain hc hm hX).2 (hmin X hX)]

/-- For a nonempty subset chain `C`, `chainMax C hC` belongs to `C`. -/
theorem chainMax_mem {C : Finset (Finset α)} (hC : C.Nonempty)
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : chainMax C hC ∈ C := by
  obtain ⟨M, hM, hmax⟩ := exists_max_image C card hC
  rwa [chainMax_eq_of_mem hC hM fun X hX ↦ (subset_iff_card_le_of_isChain hc hX hM).2 (hmax X hX)]

/-- Membership in `chainsWithMinMem x₀ S` expressed via `chainMin`. -/
theorem mem_chainsWithMinMem_iff_chainMin {x₀ : α} {S : Finset α} {C : Finset (Finset α)} :
    C ∈ chainsWithMinMem x₀ S ↔
      ∃ (hC : C.Nonempty), C ⊆ S.powerset ∧ IsChain (· ⊆ ·) (C : Set (Finset α)) ∧
        S ∈ C ∧ x₀ ∈ chainMin C hC := by
  rw [mem_chainsWithMinMem]
  exact ⟨fun ⟨hsub, hc, hS⟩ ↦ ⟨⟨S, hS⟩, fun X hX ↦ mem_powerset.2 (hsub X hX).2, hc, hS,
    (mem_chainMin_iff ⟨S, hS⟩).2 fun X hX ↦ (hsub X hX).1⟩, fun ⟨hC, hp, hc, hS, hx⟩ ↦
    ⟨fun X hX ↦ ⟨(mem_chainMin_iff hC).1 hx X hX, mem_powerset.1 (hp hX)⟩, hc, hS⟩⟩

/-- Canonical order isomorphism `Fin #C ≃o ↥C` enumerating a finite subset chain in strictly
ascending order; its inverse maps `X : ↥C` to its rank `#(C.filter (· ⊂ X))`. -/
noncomputable def chainOrderIsoFin (C : Finset (Finset α))
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : Fin #C ≃o ↥C := by
  let rank : ↥C → Fin #C := fun X ↦
    ⟨#(C.filter (· ⊂ X.val)), card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _,
      fun h ↦ (mem_filter.1 (Eq.mp (congrArg (X.val ∈ ·) h.symm) X.property)).2.false⟩)⟩
  have hstrict : StrictMono rank := fun X Y hXY ↦
    card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun _ hZ ↦
      mem_filter.2 ⟨(mem_filter.1 hZ).1, (mem_filter.1 hZ).2.trans hXY⟩, fun heq ↦
      (mem_filter.1 (Eq.mp (congrArg (X.val ∈ ·) heq.symm)
          (mem_filter.2 ⟨X.property, hXY⟩))).2.false⟩)
  have hrel : ∀ X Y : ↥C, rank X ≤ rank Y ↔ X ≤ Y := fun X Y ↦
    ⟨fun hle ↦ if hXY : X =
        Y then hXY.le else (hc X.property Y.property (Subtype.coe_ne_coe.2 hXY)).elim id
        fun h ↦ (hstrict (lt_of_le_of_ne (show Y ≤ X from h) (Ne.symm hXY))).not_ge hle |>.elim,
      fun hle ↦ (lt_or_eq_of_le hle).elim (fun h ↦ (hstrict h).le) (· ▸ le_rfl)⟩
  have hbij : Function.Bijective rank := (Fintype.bijective_iff_injective_and_card rank).2
    ⟨fun X Y h ↦ le_antisymm ((hrel X Y).1 h.le) ((hrel Y X).1 h.symm.le), by simp⟩
  exact ({ toEquiv := Equiv.ofBijective rank hbij, map_rel_iff' := hrel _ _ } : ↥C ≃o Fin #C).symm

@[simp] theorem chainOrderIsoFin_symm_val (C : Finset (Finset α))
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) (X : ↥C) :
    ((chainOrderIsoFin C hc).symm X : ℕ) = #(C.filter (· ⊂ X.val)) := by rfl

/-- The strictly-ascending list of elements of a finite subset chain `C`, ordered by `· ⊂ ·`. -/
noncomputable def chainList (C : Finset (Finset α))
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : List (Finset α) :=
  List.ofFn fun i : Fin #C ↦ (chainOrderIsoFin C hc i).val

theorem chainList_def (C : Finset (Finset α)) (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) :
    chainList C hc = List.ofFn fun i : Fin #C ↦ (chainOrderIsoFin C hc i).val := by rfl

@[simp] theorem chainList_length (C : Finset (Finset α))
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : (chainList C hc).length = #C := by
  rw [chainList_def, List.length_ofFn]

@[simp] theorem mem_chainList {C : Finset (Finset α)} (hc : IsChain (· ⊆ ·) (C : Set (Finset α)))
    {X : Finset α} : X ∈ chainList C hc ↔ X ∈ C := by
  rw [chainList_def, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (chainOrderIsoFin C hc i).property,
    fun hX ↦ ⟨(chainOrderIsoFin C hc).symm ⟨X, hX⟩, by simp⟩⟩

@[simp] theorem chainList_toFinset (C : Finset (Finset α))
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : (chainList C hc).toFinset = C := by ext; simp

theorem chainList_pairwise_ssubset (C : Finset (Finset α))
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : (chainList C hc).Pairwise (· ⊂ ·) := by
  rw [chainList_def, List.pairwise_iff_getElem]
  intro i j _ _ hij; rw [List.getElem_ofFn, List.getElem_ofFn]
  exact (chainOrderIsoFin C hc).strictMono (Fin.mk_lt_mk.2 hij)

private lemma pairwise_ssubset_isChain {l : List (Finset α)} (hl : l.Pairwise (· ⊂ ·)) :
    IsChain (· ⊆ ·) ((l.toFinset : Finset (Finset α)) : Set (Finset α)) := by
  induction l with | nil => simp | cons _ _ ih =>
    rcases List.pairwise_cons.1 hl with ⟨hxlt, hxs⟩
    intro A hA B hB hne; rw [mem_coe, List.mem_toFinset] at hA hB
    rcases List.mem_cons.1 hA with rfl | hA' <;> rcases List.mem_cons.1 hB with rfl | hB'
    · exact (hne rfl).elim
    · exact Or.inl (hxlt B hB').le
    · exact Or.inr (hxlt A hA').le
    · exact ih hxs (List.mem_toFinset.2 hA') (List.mem_toFinset.2 hB') hne

private lemma list_eq_of_pairwise_ssubset_of_toFinset_eq {l₁ l₂ : List (Finset α)}
    (h₁ : l₁.Pairwise (· ⊂ ·)) (h₂ : l₂.Pairwise (· ⊂ ·)) (heq : l₁.toFinset = l₂.toFinset) :
    l₁ = l₂ :=
  ((List.perm_ext_iff_of_nodup (h₁.imp fun h ↦ h.ne) (h₂.imp fun h ↦ h.ne)).2 fun x ↦ by
    simp only [← List.mem_toFinset, heq]).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ (h1.trans h2).false.elim) h₁ h₂

/-- The incremental block `X \ pred(X)` at `X` in `C`, defined as `X \ ⋃ {Y ∈ C | Y ⊂ X}`. -/
@[expose] def chainBlockAt (C : Finset (Finset α)) (X : Finset α) : Finset α :=
  X \ (C.filter (· ⊂ X)).biUnion id

theorem chainBlockAt_def (C : Finset (Finset α)) (X : Finset α) :
    chainBlockAt C X = X \ (C.filter (· ⊂ X)).biUnion id := rfl

@[simp, grind =] theorem mem_chainBlockAt {C : Finset (Finset α)} {X : Finset α} {a : α} :
    a ∈ chainBlockAt C X ↔ a ∈ X ∧ ∀ Y ∈ C, Y ⊂ X → a ∉ Y := by
  simp [chainBlockAt_def, mem_sdiff, mem_biUnion, mem_filter]

theorem chainBlockAt_subset (C : Finset (Finset α)) (X : Finset α) :
    chainBlockAt C X ⊆ X := sdiff_subset

@[simp] theorem chainBlockAt_chainMin {C : Finset (Finset α)} (hC : C.Nonempty) :
    chainBlockAt C (chainMin C hC) = chainMin C hC := by
  ext a; simp only [mem_chainBlockAt, and_iff_left_iff_imp]
  exact fun _ Y hYC hlt ↦ (hlt.not_ge (chainMin_subset hC hYC)).elim

/-- On a chain `C`, the incremental block at any nonempty set `X` is nonempty. -/
theorem chainBlockAt_nonempty {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {X : Finset α} (hne : X.Nonempty) :
    (chainBlockAt C X).Nonempty := by
  let P := C.filter (· ⊂ X)
  by_cases hP : P.Nonempty
  · obtain ⟨a, haX, haM⟩ := exists_of_ssubset
      (mem_filter.1 (chainMax_mem hP (hc.mono (coe_subset.2 (filter_subset _ _))))).2
    exact ⟨a, mem_chainBlockAt.2 ⟨haX, fun _ hYC hYX haY ↦
      haM (subset_chainMax hP (mem_filter.2 ⟨hYC, hYX⟩) haY)⟩⟩
  · exact let ⟨a, haX⟩ := hne
      ⟨a, mem_chainBlockAt.2 ⟨haX, fun Y hYC hYX _ ↦ hP ⟨Y, mem_filter.2 ⟨hYC, hYX⟩⟩⟩⟩

/-- Incremental blocks at distinct members of a chain `C` are pairwise disjoint. -/
theorem disjoint_chainBlockAt_of_ne {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {X Y : Finset α}
    (hX : X ∈ C) (hY : Y ∈ C) (hne : X ≠ Y) : Disjoint (chainBlockAt C X) (chainBlockAt C Y) :=
  disjoint_left.2 fun _ haX haY ↦ (hc hX hY hne).elim
    (fun h ↦ (mem_chainBlockAt.1 haY).2 X hX (lt_of_le_of_ne h hne) (mem_chainBlockAt.1 haX).1)
    (fun h ↦ (mem_chainBlockAt.1 haX).2 Y hY (lt_of_le_of_ne h hne.symm) (mem_chainBlockAt.1 haY).1)

/-- The disjoint union of incremental blocks over `{Y ∈ C | Y ⊆ X}` recovers `X` for `X ∈ C`. -/
theorem biUnion_chainBlockAt_filter_subset {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {X : Finset α} (hX : X ∈ C) :
    (C.filter (· ⊆ X)).biUnion (chainBlockAt C) = X := by
  ext a; simp only [mem_biUnion, mem_filter, mem_chainBlockAt]
  refine ⟨fun ⟨_, ⟨_, hYX⟩, haY, _⟩ ↦ hYX haY, fun haX ↦ ?_⟩
  let Ca := C.filter (a ∈ ·); have hCa : Ca.Nonempty := ⟨X, mem_filter.2 ⟨hX, haX⟩⟩
  have hY₀ := chainMin_mem hCa (hc.mono (coe_subset.2 (filter_subset _ _)))
  exact ⟨chainMin Ca hCa, ⟨(mem_filter.1 hY₀).1, chainMin_subset hCa (mem_filter.2 ⟨hX, haX⟩)⟩,
    (mem_filter.1 hY₀).2, fun _ hZC hZY haZ ↦
      hZY.not_ge (chainMin_subset hCa (mem_filter.2 ⟨hZC, haZ⟩))⟩

/-- The disjoint union of all incremental blocks of a nonempty chain `C` equals `chainMax C hC`. -/
theorem biUnion_chainBlockAt_eq_chainMax {C : Finset (Finset α)} (hC : C.Nonempty)
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : C.biUnion (chainBlockAt C) = chainMax C hC := by
  have h := biUnion_chainBlockAt_filter_subset hc (chainMax_mem hC hc)
  rwa [filter_true_of_mem fun Y hY ↦ subset_chainMax hC hY] at h

end EndpointsAndBlocks

/-! ### Ordered partitions and bijection with `chainsWithMinMem` -/

section OrderedPartitions
variable {α : Type*} [DecidableEq α]

/-- An ordered set partition of `S`: a list of nonempty, pairwise disjoint subsets with union `S`.
-/
@[expose] def IsOrderedPartition (S : Finset α) (L : List (Finset α)) : Prop :=
  (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = S

theorem isOrderedPartition_iff {S : Finset α} {L : List (Finset α)} :
    IsOrderedPartition S L ↔
      (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = S := Iff.rfl

instance instDecidableIsOrderedPartition (S : Finset α) (L : List (Finset α)) :
    Decidable (IsOrderedPartition S L) := decidable_of_iff' _ isOrderedPartition_iff

/-- An ordered set partition of `S` whose first block contains `x₀`. -/
@[expose] def IsOrderedPartitionFrom (x₀ : α) (S : Finset α) (L : List (Finset α)) : Prop :=
  IsOrderedPartition S L ∧ match L with | [] => False | B :: _ => x₀ ∈ B

theorem isOrderedPartitionFrom_iff {x₀ : α} {S : Finset α} {L : List (Finset α)} :
    IsOrderedPartitionFrom x₀ S L ↔
      IsOrderedPartition S L ∧ match L with | [] => False | B :: _ => x₀ ∈ B := Iff.rfl

instance instDecidableIsOrderedPartitionFrom (x₀ : α) (S : Finset α) (L : List (Finset α)) :
    Decidable (IsOrderedPartitionFrom x₀ S L) := by
  rw [isOrderedPartitionFrom_iff]; cases L <;> exact inferInstance

/-- Cumulative prefix unions of a list of finite sets starting from an accumulator `acc`. -/
@[expose] def prefixUnionsAux (acc : Finset α) : List (Finset α) → List (Finset α)
  | [] => [] | B :: rest => (acc ∪ B) :: prefixUnionsAux (acc ∪ B) rest

/-- The finset of cumulative prefix unions of a list of finite sets. -/
@[expose] def prefixUnions (L : List (Finset α)) : Finset (Finset α) :=
  (prefixUnionsAux ∅ L).toFinset

theorem prefixUnions_def (L : List (Finset α)) :
    prefixUnions L = (prefixUnionsAux ∅ L).toFinset := rfl

@[simp] theorem length_prefixUnionsAux (acc : Finset α) (L : List (Finset α)) :
    (prefixUnionsAux acc L).length = L.length := by
  induction L generalizing acc with | nil => rfl | cons _ _ ih => simp [prefixUnionsAux, ih]

private lemma subset_of_mem_prefixUnionsAux {acc : Finset α} {L : List (Finset α)} {X : Finset α}
    (hX : X ∈ prefixUnionsAux acc L) : acc ⊆ X ∧ X ⊆ acc ∪ L.foldr (· ∪ ·) ∅ := by
  induction L generalizing acc with
  | nil => simp [prefixUnionsAux] at hX
  | cons _ _ ih =>
    exact (List.mem_cons.1 hX).elim
      (· ▸ ⟨subset_union_left, union_subset_union Subset.rfl subset_union_left⟩)
      fun hr ↦ let ⟨h1, h2⟩ := ih hr
        ⟨subset_union_left.trans h1, by simpa only [List.foldr_cons, union_assoc] using h2⟩

private lemma ssubset_union_disj {acc B : Finset α} (hne : B.Nonempty) (hd : Disjoint acc B) :
    acc ⊂ acc ∪ B :=
  let ⟨_, haB⟩ := hne
  Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left,
    fun h ↦ disjoint_left.1 hd (h ▸ mem_union_right acc haB) haB⟩

private lemma ssubset_of_mem_prefixUnionsAux {acc : Finset α} {L : List (Finset α)} {X : Finset α}
    (hne : ∀ B ∈ L, B.Nonempty) (hd : ∀ B ∈ L, Disjoint acc B)
    (hX : X ∈ prefixUnionsAux acc L) : acc ⊂ X := by
  cases L with | nil => simp [prefixUnionsAux] at hX | cons B _ =>
    have hlt := ssubset_union_disj (hne B (List.mem_cons_self ..)) (hd B (List.mem_cons_self ..))
    exact (List.mem_cons.1 hX).elim (· ▸ hlt) fun hr ↦
      hlt.trans_le (subset_of_mem_prefixUnionsAux hr).1

private lemma pairwise_ssubset_prefixUnionsAux (acc : Finset α) (L : List (Finset α))
    (hne : ∀ B ∈ L, B.Nonempty) (hpw : L.Pairwise Disjoint) (hd : ∀ B ∈ L, Disjoint acc B) :
    (prefixUnionsAux acc L).Pairwise (· ⊂ ·) := by
  induction L generalizing acc with | nil => exact .nil | cons B rest ih =>
    rcases List.pairwise_cons.1 hpw with ⟨hBr, hpw'⟩
    have hne' := fun C hC ↦ hne C (List.mem_cons_of_mem B hC)
    have hd' := fun C hC ↦ disjoint_union_left.2 ⟨hd C (List.mem_cons_of_mem B hC), hBr C hC⟩
    exact List.pairwise_cons.2 ⟨fun _ ↦ ssubset_of_mem_prefixUnionsAux hne' hd',
      ih (acc ∪ B) hne' hpw' hd'⟩

private lemma foldr_union_mem_prefixUnionsAux {acc : Finset α} {L : List (Finset α)} (hL : L ≠ []) :
    acc ∪ L.foldr (· ∪ ·) ∅ ∈ prefixUnionsAux acc L := by
  induction L generalizing acc with | nil => exact (hL rfl).elim | cons B rest ih =>
    cases rest with | nil => simp [prefixUnionsAux] | cons C cs =>
      exact List.mem_cons_of_mem _ (by
        simpa only [List.foldr_cons, union_assoc] using ih (acc := acc ∪ B) (List.cons_ne_nil C cs))

private lemma map_chainBlockAt_prefixUnionsAux (P : Finset (Finset α)) (acc : Finset α)
    (L : List (Finset α)) (hne : ∀ B ∈ L, B.Nonempty) (hpw : L.Pairwise Disjoint)
    (hd : ∀ B ∈ L, Disjoint acc B) (hsub : ∀ X ∈ prefixUnionsAux acc L, X ∈ P)
    (hprev : ∀ Y ∈ P, Y ∉ prefixUnionsAux acc L → Y ⊆ acc) (hacc : acc = ∅ ∨ acc ∈ P) :
    (prefixUnionsAux acc L).map (chainBlockAt P) = L := by
  induction L generalizing acc with | nil => rfl | cons B rest ih =>
    rcases List.pairwise_cons.1 hpw with ⟨hBr, hpw'⟩
    have hne' := fun C hC ↦ hne C (List.mem_cons_of_mem B hC)
    have hd' := fun C hC ↦ disjoint_union_left.2 ⟨hd C (List.mem_cons_of_mem B hC), hBr C hC⟩
    have hhead : chainBlockAt P (acc ∪ B) = B := by
      ext a; rw [mem_chainBlockAt]
      refine ⟨fun ⟨ha, hnot⟩ ↦ (mem_union.1 ha).resolve_left fun ha_acc ↦
          hnot acc (hacc.resolve_left (by rintro rfl; exact notMem_empty a ha_acc))
            (ssubset_union_disj (hne B (List.mem_cons_self ..)) (hd B (List.mem_cons_self ..)))
            ha_acc,
        fun haB ↦ ⟨mem_union_right acc haB, fun Y hYP hlt haY ↦
          disjoint_left.1 (hd B (List.mem_cons_self ..))
            (hprev Y hYP (fun hYin ↦ (List.mem_cons.1 hYin).elim (fun h ↦ (h ▸ hlt).false)
              fun hr ↦ (hlt.trans (ssubset_of_mem_prefixUnionsAux hne' hd' hr)).false) haY) haB⟩⟩
    rw [prefixUnionsAux, List.map_cons, hhead]; congr 1
    exact ih (acc ∪ B) hne' hpw' hd' (fun X hX ↦ hsub X (List.mem_cons_of_mem _ hX))
      (fun Y hYP hYn ↦ if hYeq : Y = acc ∪ B then hYeq.le else
        (hprev Y hYP (by simp [prefixUnionsAux, hYeq, hYn])).trans subset_union_left)
      (Or.inr (hsub (acc ∪ B) (List.mem_cons_self ..)))

private lemma prefixUnionsAux_map_chainBlockAt (P : Finset (Finset α)) (acc : Finset α)
    (A : List (Finset α)) (hpw : A.Pairwise (· ⊂ ·)) (hacc_sub : ∀ Z ∈ A, acc ⊆ Z)
    (hcov : ∀ Y ∈ P, Y ∉ A → Y ⊆ acc) : prefixUnionsAux acc (A.map (chainBlockAt P)) = A := by
  induction A generalizing acc with | nil => rfl | cons X rest ih =>
    rcases List.pairwise_cons.1 hpw with ⟨hXlt, hpw'⟩
    have haccX : acc ⊆ X := hacc_sub X (List.mem_cons_self ..)
    have hstep : acc ∪ chainBlockAt P X = X := by
      ext a; simp only [mem_union, mem_chainBlockAt]
      exact ⟨fun h ↦ h.elim (fun ha ↦ haccX ha) (·.1), fun haX ↦ if ha : a ∈ acc then Or.inl ha
        else Or.inr ⟨haX, fun Y hYP hYX haY ↦ ha (hcov Y hYP (by
          simp only [List.mem_cons, not_or]
          exact ⟨hYX.ne, fun hr ↦ (hYX.trans (hXlt Y hr)).false⟩) haY)⟩⟩
    rw [List.map_cons, prefixUnionsAux, hstep]; congr 1
    exact ih X hpw' (fun Z hZ ↦ (hXlt Z hZ).le) fun Y hYP hYn ↦
      if hYX : Y = X then hYX.le else (hcov Y hYP (by simp [hYX, hYn])).trans haccX

/-- Explicit bijection between ordered partitions of $S$ whose first block contains $x_0$ and
subset chains in `chainsWithMinMem x₀ S`. -/
noncomputable def orderedPartitionEquivChainsWithMinMem (x₀ : α) (S : Finset α) :
    {L : List (Finset α) // IsOrderedPartitionFrom x₀ S L} ≃
      {C // C ∈ chainsWithMinMem x₀ S} where
  toFun := fun ⟨L, ⟨hne, hpw, hfold⟩, hfirst⟩ ↦ ⟨prefixUnions L, by
    refine mem_chainsWithMinMem.2 ⟨?_, pairwise_ssubset_isChain
      (pairwise_ssubset_prefixUnionsAux ∅ L hne hpw fun _ _ ↦ disjoint_empty_left _), ?_⟩
    · cases L with | nil => exact False.elim hfirst | cons B rest =>
        intro X hX; rw [prefixUnions_def, List.mem_toFinset] at hX
        have hsub := (subset_of_mem_prefixUnionsAux hX).2; rw [empty_union, hfold] at hsub
        simp only [prefixUnionsAux, empty_union, List.mem_cons] at hX
        exact ⟨(hX.elim (· ▸ Subset.rfl) fun hr ↦ (subset_of_mem_prefixUnionsAux hr).1) hfirst,
          hsub⟩
    · rw [prefixUnions_def, List.mem_toFinset, ← hfold, ← empty_union (L.foldr _ ∅)]
      exact foldr_union_mem_prefixUnionsAux (by rintro rfl; exact hfirst)⟩
  invFun := fun ⟨C, hCmem⟩ ↦
    ⟨(chainList C (mem_chainsWithMinMem.1 hCmem).2.1).map (chainBlockAt C), by
      rcases mem_chainsWithMinMem.1 hCmem with ⟨hsub, hc, hS⟩
      refine ⟨⟨fun _ hB ↦ ?_, ?_, ?_⟩, ?_⟩
      · rcases List.mem_map.1 hB with ⟨X, hX, rfl⟩
        exact chainBlockAt_nonempty hc ⟨x₀, (hsub X ((mem_chainList hc).1 hX)).1⟩
      · rw [List.pairwise_map]
        exact (chainList_pairwise_ssubset C hc).imp_of_mem fun {X Y} hX hY hXY ↦
          disjoint_chainBlockAt_of_ne hc ((mem_chainList hc).1 hX) ((mem_chainList hc).1 hY) hXY.ne
      · have hmax : C.biUnion (chainBlockAt C) = S := by
          rw [biUnion_chainBlockAt_eq_chainMax ⟨S, hS⟩ hc,
            chainMax_eq_of_mem ⟨S, hS⟩ hS fun X hX ↦ (hsub X hX).2]
        ext a; have hm : ∀ l : List (Finset α), a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ l, a ∈ B :=
          fun l ↦ by induction l with | nil => simp | cons _ _ ih => simp [ih]
        have hiff : a ∈ S ↔ a ∈ C.biUnion (chainBlockAt C) := by rw [hmax]
        rw [hm, hiff, mem_biUnion]; simp only [List.mem_map, mem_chainList]
        exact ⟨fun ⟨_, ⟨X, h, rfl⟩, ha⟩ ↦ ⟨X, h, ha⟩, fun ⟨X, h, ha⟩ ↦ ⟨_, ⟨X, h, rfl⟩, ha⟩⟩
      · cases hL : chainList C hc with
        | nil => exact List.not_mem_nil (hL ▸ (mem_chainList hc).2 hS)
        | cons X _ =>
          simp only [List.map_cons]
          have hpw := chainList_pairwise_ssubset C hc; rw [hL, List.pairwise_cons] at hpw
          exact mem_chainBlockAt.2 ⟨(hsub X ((mem_chainList hc).1 (hL ▸ List.mem_cons_self ..))).1,
            fun Y hYC hYX _ ↦ (List.mem_cons.1 (hL ▸ (mem_chainList hc).2 hYC)).elim
              (fun h ↦ (h ▸ hYX).false) fun hr ↦ (hYX.trans (hpw.1 Y hr)).false⟩⟩
  left_inv := fun ⟨L, ⟨hne, hpw, _⟩, _⟩ ↦ Subtype.ext <| by
    dsimp only
    have hpw_pre := pairwise_ssubset_prefixUnionsAux ∅ L hne hpw fun _ _ ↦ disjoint_empty_left _
    have hC : IsChain (· ⊆ ·) ((prefixUnions L : Finset (Finset α)) : Set (Finset α)) :=
      pairwise_ssubset_isChain hpw_pre
    rw [list_eq_of_pairwise_ssubset_of_toFinset_eq (chainList_pairwise_ssubset _ hC) hpw_pre
      (by simp [prefixUnions_def])]
    exact map_chainBlockAt_prefixUnionsAux (prefixUnions L) ∅ L hne hpw
      (fun _ _ ↦ disjoint_empty_left _) (fun _ hX ↦ List.mem_toFinset.2 hX)
      (fun _ hY hn ↦ (hn (List.mem_toFinset.1 hY)).elim) (Or.inl rfl)
  right_inv := fun ⟨C, hCmem⟩ ↦ Subtype.ext <| by
    dsimp only; have hc := (mem_chainsWithMinMem.1 hCmem).2.1
    rw [prefixUnions_def, prefixUnionsAux_map_chainBlockAt C ∅ (chainList C hc)
      (chainList_pairwise_ssubset C hc) (fun _ _ ↦ empty_subset _)
      (fun _ hYC hn ↦ (hn ((mem_chainList hc).2 hYC)).elim), chainList_toFinset]

@[simp] theorem orderedPartitionEquivChainsWithMinMem_apply (x₀ : α) (S : Finset α) (L) :
    (orderedPartitionEquivChainsWithMinMem x₀ S L).val = prefixUnions L.val := by
  rcases L with ⟨L, ⟨_, _, _⟩, _⟩; rfl

theorem card_orderedPartitionEquivChainsWithMinMem (x₀ : α) (S : Finset α) (L) :
    #(orderedPartitionEquivChainsWithMinMem x₀ S L).val = L.val.length := by
  rcases L with ⟨L, ⟨hne, hpw, _⟩, _⟩
  rw [orderedPartitionEquivChainsWithMinMem_apply, prefixUnions_def,
    List.toFinset_card_of_nodup ((pairwise_ssubset_prefixUnionsAux ∅ L hne hpw
      fun _ _ ↦ disjoint_empty_left _).imp fun h ↦ h.ne), length_prefixUnionsAux]

end OrderedPartitions

/-! ### Translation and pivot-splitting equivalences -/

section SplitAndTranslate
variable {α : Type*} [DecidableEq α]

private lemma isChain_image_mono {C : Finset (Finset α)} {f : Finset α → Finset α}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) (hf : Monotone f) :
    IsChain (· ⊆ ·) ((C.image f : Finset (Finset α)) : Set (Finset α)) := by
  intro _ h₁ _ h₂ hne
  rcases mem_image.1 (mem_coe.1 h₁) with ⟨X, hX, rfl⟩
  rcases mem_image.1 (mem_coe.1 h₂) with ⟨Y, hY, rfl⟩
  exact (hc hX hY fun h ↦ hne (congrArg f h)).imp (hf ·) (hf ·)

/-- Relative-complement translation equivalence between `chainsFromTo A B` and
`chainsFromTo ∅ (B \ A)` for $A \subseteq B$. -/
def chainsFromToEquivEmptySdiff {A B : Finset α} (hAB : A ⊆ B) :
    {C // C ∈ chainsFromTo A B} ≃ {D // D ∈ chainsFromTo ∅ (B \ A)} where
  toFun C := ⟨C.val.image (· \ A), by
    rcases mem_chainsFromTo.1 C.property with ⟨hsub, hc, hA, hB⟩
    refine mem_chainsFromTo.2 ⟨fun _ hY ↦ ?_,
      isChain_image_mono hc fun _ _ h ↦ sdiff_subset_sdiff h Subset.rfl,
      mem_image.2 ⟨A, hA, Finset.sdiff_self A⟩, mem_image.2 ⟨B, hB, rfl⟩⟩
    rcases mem_image.1 hY with ⟨X, hXC, rfl⟩
    exact ⟨empty_subset _, sdiff_subset_sdiff (hsub X hXC).2 Subset.rfl⟩⟩
  invFun D := ⟨D.val.image (A ∪ ·), by
    rcases mem_chainsFromTo.1 D.property with ⟨hsub, hc, h0, hBA⟩
    refine mem_chainsFromTo.2 ⟨fun _ hX ↦ ?_,
      isChain_image_mono hc fun _ _ h ↦ union_subset_union Subset.rfl h,
      mem_image.2 ⟨∅, h0, union_empty A⟩, mem_image.2 ⟨B \ A, hBA, union_sdiff_of_subset hAB⟩⟩
    rcases mem_image.1 hX with ⟨Y, hYD, rfl⟩
    exact ⟨subset_union_left, union_subset hAB ((hsub Y hYD).2.trans sdiff_subset)⟩⟩
  left_inv C := Subtype.ext <| by
    dsimp only; rw [image_image]
    exact (image_congr fun X hX ↦ union_sdiff_of_subset
      ((mem_chainsFromTo.1 C.property).1 X hX).1).trans image_id'
  right_inv D := Subtype.ext <| by
    dsimp only; rw [image_image]
    exact (image_congr fun Y hY ↦ union_sdiff_cancel_left
      (disjoint_sdiff.mono_right ((mem_chainsFromTo.1 D.property).1 Y hY).2)).trans image_id'

@[simp] theorem chainsFromToEquivEmptySdiff_apply {A B : Finset α} (hAB : A ⊆ B)
    (C : {C // C ∈ chainsFromTo A B}) : (chainsFromToEquivEmptySdiff hAB C).val =
        C.val.image (· \ A) :=
  by rfl

@[simp] theorem chainsFromToEquivEmptySdiff_symm_apply {A B : Finset α} (hAB : A ⊆ B)
    (D : {D // D ∈ chainsFromTo ∅ (B \ A)}) :
    ((chainsFromToEquivEmptySdiff hAB).symm D).val = D.val.image (A ∪ ·) := by rfl

theorem card_chainsFromToEquivEmptySdiff {A B : Finset α} (hAB : A ⊆ B)
    (C : {C // C ∈ chainsFromTo A B}) : #(chainsFromToEquivEmptySdiff hAB C).val = #C.val := by
  rw [chainsFromToEquivEmptySdiff_apply]; refine card_image_of_injOn fun X hX Y hY h ↦ ?_
  have h1 := congrArg (A ∪ ·) h
  rwa [union_sdiff_of_subset ((mem_chainsFromTo.1 C.property).1 X hX).1,
    union_sdiff_of_subset ((mem_chainsFromTo.1 C.property).1 Y hY).1] at h1

private lemma isChain_union_of_split {L R : Finset (Finset α)} {M : Finset α}
    (hL : IsChain (· ⊆ ·) (L : Set (Finset α))) (hR : IsChain (· ⊆ ·) (R : Set (Finset α)))
    (hLM : ∀ X ∈ L, X ⊆ M) (hMR : ∀ Y ∈ R, M ⊆ Y) :
    IsChain (· ⊆ ·) ((L ∪ R : Finset (Finset α)) : Set (Finset α)) := by
  intro X hX Y hY hne
  rcases mem_union.1 (mem_coe.1 hX) with hXL | hXR <;>
    rcases mem_union.1 (mem_coe.1 hY) with hYL | hYR
  · exact hL hXL hYL hne
  · exact Or.inl ((hLM X hXL).trans (hMR Y hYR))
  · exact Or.inr ((hLM Y hYL).trans (hMR X hXR))
  · exact hR hXR hYR hne

private lemma filter_union_split_left {L R : Finset (Finset α)} {M : Finset α}
    (hLM : ∀ X ∈ L, X ⊆ M) (hMR : ∀ Y ∈ R, M ⊆ Y) (hML : M ∈ L) : (L ∪ R).filter (· ⊆ M) = L := by
  ext X; simp only [mem_filter, mem_union]
  exact ⟨fun ⟨h, hXM⟩ ↦ h.elim id fun hXR ↦ Subset.antisymm hXM (hMR X hXR) ▸ hML,
    fun hXL ↦ ⟨Or.inl hXL, hLM X hXL⟩⟩

private lemma filter_union_split_right {L R : Finset (Finset α)} {M : Finset α}
    (hLM : ∀ X ∈ L, X ⊆ M) (hMR : ∀ Y ∈ R, M ⊆ Y) (hMRm : M ∈ R) : (L ∪ R).filter (M ⊆ ·) = R := by
  ext X; simp only [mem_filter, mem_union]
  exact ⟨fun ⟨h, hMX⟩ ↦ h.elim (fun hXL ↦ Subset.antisymm (hLM X hXL) hMX ▸ hMRm) id,
    fun hXR ↦ ⟨Or.inr hXR, hMR X hXR⟩⟩

private lemma card_union_of_split {L R : Finset (Finset α)} {M : Finset α}
    (hLM : ∀ X ∈ L, X ⊆ M) (hMR : ∀ Y ∈ R, M ⊆ Y) (hML : M ∈ L) (hMRm : M ∈ R) :
    #(L ∪ R) + 1 = #L + #R := by
  have hinter : L ∩ R = {M} := by
    ext X; simp only [mem_inter, mem_singleton]
    exact ⟨fun ⟨hXL, hXR⟩ ↦ Subset.antisymm (hLM X hXL) (hMR X hXR), (· ▸ ⟨hML, hMRm⟩)⟩
  have h := card_union_add_card_inter L R; rwa [hinter, card_singleton] at h

private lemma union_filter_split_of_isChain {C : Finset (Finset α)} {M : Finset α}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) (hM : M ∈ C) :
    C.filter (· ⊆ M) ∪ C.filter (M ⊆ ·) = C := by
  ext X; simp only [mem_union, mem_filter]
  exact ⟨fun h ↦ h.elim (·.1) (·.1), fun hXC ↦ if hXM : X = M then Or.inl ⟨hXC, hXM.le⟩
    else (hc hXC hM hXM).imp (⟨hXC, ·⟩) (⟨hXC, ·⟩)⟩

private def mkSplitEquiv {M : Finset α} {P PL PR : Finset (Finset α) → Prop}
    (hmap : ∀ {C}, P C → M ∈ C → PL (C.filter (· ⊆ M)) ∧ PR (C.filter (M ⊆ ·)))
    (hinv : ∀ {L R}, PL L → PR R → P (L ∪ R) ∧ M ∈ L ∪ R)
    (hch : ∀ {C}, P C → IsChain (· ⊆ ·) (C : Set (Finset α)))
    (hL : ∀ {L}, PL L → (∀ X ∈ L, X ⊆ M) ∧ M ∈ L)
    (hR : ∀ {R}, PR R → (∀ Y ∈ R, M ⊆ Y) ∧ M ∈ R) :
    {C : Finset (Finset α) // P C ∧ M ∈ C} ≃ {L // PL L} × {R // PR R} where
  toFun C := ⟨⟨C.val.filter (· ⊆ M), (hmap C.property.1 C.property.2).1⟩,
    ⟨C.val.filter (M ⊆ ·), (hmap C.property.1 C.property.2).2⟩⟩
  invFun p := ⟨p.1.val ∪ p.2.val, hinv p.1.property p.2.property⟩
  left_inv C := Subtype.ext (union_filter_split_of_isChain (hch C.property.1) C.property.2)
  right_inv p := Prod.ext
    (Subtype.ext (filter_union_split_left (hL p.1.property).1 (hR p.2.property).1
        (hL p.1.property).2))
    (Subtype.ext (filter_union_split_right (hL p.1.property).1 (hR p.2.property).1
        (hR p.2.property).2))

/-- Splitting equivalence for `chainsFromTo A B` passing through `M` (`A ⊆ M ⊆ B`). -/
def splitChainsFromToAtEquiv {A M B : Finset α} (hAM : A ⊆ M) (hMB : M ⊆ B) :
    {C // C ∈ chainsFromTo A B ∧ M ∈ C} ≃
      {L // L ∈ chainsFromTo A M} × {R // R ∈ chainsFromTo M B} := mkSplitEquiv
  (fun hC hMC ↦ let ⟨hsub, hc, hA, hB⟩ := mem_chainsFromTo.1 hC
    ⟨mem_chainsFromTo.2 ⟨fun _ h ↦ ⟨(hsub _ (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩,
      hc.mono (coe_subset.2 (filter_subset _ _)), mem_filter.2 ⟨hA, hAM⟩,
      mem_filter.2 ⟨hMC, Subset.rfl⟩⟩, mem_chainsFromTo.2
      ⟨fun _ h ↦ ⟨(mem_filter.1 h).2, (hsub _ (mem_filter.1 h).1).2⟩,
        hc.mono (coe_subset.2 (filter_subset _ _)), mem_filter.2 ⟨hMC, Subset.rfl⟩,
        mem_filter.2 ⟨hB, hMB⟩⟩⟩)
  (fun hL hR ↦ let ⟨hLs, hLc, hAL, hML⟩ := mem_chainsFromTo.1 hL
    let ⟨hRs, hRc, _, hBR⟩ := mem_chainsFromTo.1 hR
    ⟨mem_chainsFromTo.2 ⟨fun X hX ↦ (mem_union.1 hX).elim
        (fun h ↦ ⟨(hLs X h).1, (hLs X h).2.trans hMB⟩)
        fun h ↦ ⟨hAM.trans (hRs X h).1, (hRs X h).2⟩,
      isChain_union_of_split hLc hRc (fun _ h ↦ (hLs _ h).2) (fun _ h ↦ (hRs _ h).1),
      mem_union_left _ hAL, mem_union_right _ hBR⟩, mem_union_left _ hML⟩)
  (fun hC ↦ (mem_chainsFromTo.1 hC).2.1)
  (fun hL ↦ ⟨fun _ h ↦ ((mem_chainsFromTo.1 hL).1 _ h).2, (mem_chainsFromTo.1 hL).2.2.2⟩)
  (fun hR ↦ ⟨fun _ h ↦ ((mem_chainsFromTo.1 hR).1 _ h).1, (mem_chainsFromTo.1 hR).2.2.1⟩)

@[simp] theorem splitChainsFromToAtEquiv_apply_fst {A M B : Finset α} (hAM : A ⊆ M) (hMB : M ⊆ B)
    (C) : (splitChainsFromToAtEquiv hAM hMB C).1.val = C.val.filter (· ⊆ M) := by rfl

@[simp] theorem splitChainsFromToAtEquiv_apply_snd {A M B : Finset α} (hAM : A ⊆ M) (hMB : M ⊆ B)
    (C) : (splitChainsFromToAtEquiv hAM hMB C).2.val = C.val.filter (M ⊆ ·) := by rfl

@[simp] theorem splitChainsFromToAtEquiv_symm_apply {A M B : Finset α} (hAM : A ⊆ M) (hMB : M ⊆ B)
    (p) : ((splitChainsFromToAtEquiv hAM hMB).symm p).val = p.1.val ∪ p.2.val := by rfl

theorem card_splitChainsFromToAtEquiv {A M B : Finset α} (hAM : A ⊆ M) (hMB : M ⊆ B)
    (p : {L // L ∈ chainsFromTo A M} × {R // R ∈ chainsFromTo M B}) :
    #((splitChainsFromToAtEquiv hAM hMB).symm p).val + 1 = #p.1.val + #p.2.val :=
  card_union_of_split (fun _ h ↦ ((mem_chainsFromTo.1 p.1.property).1 _ h).2)
    (fun _ h ↦ ((mem_chainsFromTo.1 p.2.property).1 _ h).1)
    (mem_chainsFromTo.1 p.1.property).2.2.2 (mem_chainsFromTo.1 p.2.property).2.2.1

/-- Splitting equivalence for `chainsWithMinMem x₀ S` passing through `M` (`x₀ ∈ M ⊆ S`). -/
def splitChainsWithMinMemAtEquiv {x₀ : α} {M S : Finset α} (hxM : x₀ ∈ M) (hMS : M ⊆ S) :
    {C // C ∈ chainsWithMinMem x₀ S ∧ M ∈ C} ≃
      {L // L ∈ chainsWithMinMem x₀ M} × {R // R ∈ chainsFromTo M S} := mkSplitEquiv
  (fun hC hMC ↦ let ⟨hsub, hc, hS⟩ := mem_chainsWithMinMem.1 hC
    ⟨mem_chainsWithMinMem.2 ⟨fun _ h ↦ ⟨(hsub _ (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩,
      hc.mono (coe_subset.2 (filter_subset _ _)), mem_filter.2 ⟨hMC, Subset.rfl⟩⟩,
      mem_chainsFromTo.2 ⟨fun _ h ↦ ⟨(mem_filter.1 h).2, (hsub _ (mem_filter.1 h).1).2⟩,
        hc.mono (coe_subset.2 (filter_subset _ _)), mem_filter.2 ⟨hMC, Subset.rfl⟩,
        mem_filter.2 ⟨hS, hMS⟩⟩⟩)
  (fun hL hR ↦ let ⟨hLs, hLc, hML⟩ := mem_chainsWithMinMem.1 hL
    let ⟨hRs, hRc, _, hSR⟩ := mem_chainsFromTo.1 hR
    ⟨mem_chainsWithMinMem.2 ⟨fun X hX ↦ (mem_union.1 hX).elim
        (fun h ↦ ⟨(hLs X h).1, (hLs X h).2.trans hMS⟩) fun h ↦ ⟨(hRs X h).1 hxM, (hRs X h).2⟩,
      isChain_union_of_split hLc hRc (fun _ h ↦ (hLs _ h).2) (fun _ h ↦ (hRs _ h).1),
      mem_union_right _ hSR⟩, mem_union_left _ hML⟩)
  (fun hC ↦ (mem_chainsWithMinMem.1 hC).2.1)
  (fun hL ↦ ⟨fun _ h ↦ ((mem_chainsWithMinMem.1 hL).1 _ h).2, (mem_chainsWithMinMem.1 hL).2.2⟩)
  (fun hR ↦ ⟨fun _ h ↦ ((mem_chainsFromTo.1 hR).1 _ h).1, (mem_chainsFromTo.1 hR).2.2.1⟩)

@[simp] theorem splitChainsWithMinMemAtEquiv_apply_fst {x₀ : α} {M S : Finset α}
    (hxM : x₀ ∈ M) (hMS : M ⊆ S) (C) :
    (splitChainsWithMinMemAtEquiv hxM hMS C).1.val = C.val.filter (· ⊆ M) := by rfl

@[simp] theorem splitChainsWithMinMemAtEquiv_apply_snd {x₀ : α} {M S : Finset α}
    (hxM : x₀ ∈ M) (hMS : M ⊆ S) (C) :
    (splitChainsWithMinMemAtEquiv hxM hMS C).2.val = C.val.filter (M ⊆ ·) := by rfl

@[simp] theorem splitChainsWithMinMemAtEquiv_symm_apply {x₀ : α} {M S : Finset α}
    (hxM : x₀ ∈ M) (hMS : M ⊆ S) (p) :
    ((splitChainsWithMinMemAtEquiv hxM hMS).symm p).val = p.1.val ∪ p.2.val := by rfl

theorem card_splitChainsWithMinMemAtEquiv {x₀ : α} {M S : Finset α}
    (hxM : x₀ ∈ M) (hMS : M ⊆ S)
    (p : {L // L ∈ chainsWithMinMem x₀ M} × {R // R ∈ chainsFromTo M S}) :
    #((splitChainsWithMinMemAtEquiv hxM hMS).symm p).val + 1 = #p.1.val + #p.2.val :=
  card_union_of_split (fun _ h ↦ ((mem_chainsWithMinMem.1 p.1.property).1 _ h).2)
    (fun _ h ↦ ((mem_chainsFromTo.1 p.2.property).1 _ h).1)
    (mem_chainsWithMinMem.1 p.1.property).2.2 (mem_chainsFromTo.1 p.2.property).2.2.1

end SplitAndTranslate

/-! ### Alternating chain-sum identities over arbitrary rings -/

section AlternatingSums
variable {α : Type*} [DecidableEq α]

private lemma chainSetWeight_chainsWithMinMem_filter_eq_zero (R : Type*) [Ring R] {x₀ : α}
    {S : Finset α} {F : Finset (Finset α)} (hS : S ≠ {x₀}) (hF : {x₀} ∉ F) :
    PosetChain.chainSetWeight R ((chainsWithMinMem x₀ S).filter (F ⊆ ·)) = 0 := by
  refine PosetChain.chainSetWeight_eq_zero_of_toggle R {x₀} _
    (fun C hC ↦ ⟨S, mem_erase.2 ⟨hS, (mem_chainsWithMinMem.1 (mem_filter.1 hC).1).2.2⟩⟩)
    fun C hC ↦ ?_
  rcases mem_filter.1 hC with ⟨hCm, hFC⟩; rcases mem_chainsWithMinMem.1 hCm with ⟨hsub, hc, hSC⟩
  split_ifs
  · refine mem_filter.2 ⟨mem_chainsWithMinMem.2 ⟨fun _ h ↦ hsub _ (erase_subset _ _ h),
      hc.mono (coe_subset.2 (erase_subset _ _)), mem_erase.2 ⟨hS, hSC⟩⟩,
      fun _ hX ↦ mem_erase.2 ⟨fun heq ↦ hF (heq ▸ hX), hFC hX⟩⟩
  · refine mem_filter.2 ⟨mem_chainsWithMinMem.2 ⟨fun X hX ↦ (mem_insert.1 hX).elim
        (· ▸ ⟨mem_singleton_self x₀, singleton_subset_iff.2 (hsub S hSC).1⟩) (hsub X),
      fun X hX Y hY hne ↦ ?_, mem_insert_of_mem hSC⟩, hFC.trans (subset_insert _ _)⟩
    rcases mem_insert.1 (mem_coe.1 hX) with rfl | hXC <;>
      rcases mem_insert.1 (mem_coe.1 hY) with rfl | hYC
    · exact (hne rfl).elim
    · exact Or.inl (singleton_subset_iff.2 (hsub Y hYC).1)
    · exact Or.inr (singleton_subset_iff.2 (hsub X hXC).1)
    · exact hc hXC hYC hne

/-- Part (1), reduced exponent: `∑ C ∈ chainsWithMinMem x₀ S, (-1) ^ (#C - 1)` = `δ_{S, {x₀}}`. -/
theorem sum_chainsWithMinMem_neg_one_pow_card_sub_one (R : Type*) [Ring R] (x₀ : α) (S : Finset α) :
    ∑ C ∈ chainsWithMinMem x₀ S, (-1 : R) ^ (#C - 1) = if S = {x₀} then 1 else 0 := by
  split_ifs with hS
  · subst hS; simp
  · have h := chainSetWeight_chainsWithMinMem_filter_eq_zero R hS (notMem_empty {x₀})
    rwa [filter_true_of_mem (fun _ _ ↦ empty_subset _), PosetChain.chainSetWeight_def] at h

/-- Part (1): `∑ C ∈ chainsWithMinMem x₀ S, (-1) ^ #C` equals `-1` if `S = {x₀}`, else `0`. -/
theorem sum_chainsWithMinMem_neg_one_pow_card (R : Type*) [Ring R] (x₀ : α) (S : Finset α) :
    ∑ C ∈ chainsWithMinMem x₀ S, (-1 : R) ^ #C = if S = {x₀} then -1 else 0 := by
  rw [sum_neg_one_pow_eq_neg_weight R fun _ ↦ card_pos_of_mem_chainsWithMinMem,
    sum_chainsWithMinMem_neg_one_pow_card_sub_one]; split_ifs <;> simp

/-- Part (2), unconditional: `-(-1) ^ #(B \ A)` if `A ⊆ B`, else `0`. -/
theorem sum_chainsFromTo_neg_one_pow_card_eq_ite (R : Type*) [Ring R] (A B : Finset α) :
    ∑ C ∈ chainsFromTo A B, (-1 : R) ^ #C = if A ⊆ B then -(-1 : R) ^ #(B \ A) else 0 := by
  rw [sum_neg_one_pow_eq_neg_weight R fun _ ↦ card_pos_of_mem_chainsFromTo,
    chainsFromTo_eq_strictChainFinsetsIcc,
    ← IncidenceAlgebra.mu_eq_sum_strictChainFinsetsIcc (R := R), IncidenceAlgebra.mu_finset_apply]
  split_ifs <;> simp

/-- Part (2): for `A ⊆ B`, `∑ C ∈ chainsFromTo A B, (-1) ^ #C = -(-1) ^ #(B \ A)`. -/
theorem sum_chainsFromTo_neg_one_pow_card (R : Type*) [Ring R] {A B : Finset α} (hAB : A ⊆ B) :
    ∑ C ∈ chainsFromTo A B, (-1 : R) ^ #C = -(-1 : R) ^ #(B \ A) := by
  rw [sum_chainsFromTo_neg_one_pow_card_eq_ite, ite_eq_left hAB]

/-- Strict-inclusion form of Part (2): for `A ⊂ B`, sum equals `(-1) ^ (#(B \ A) - 1)`. -/
theorem sum_chainsFromTo_neg_one_pow_card_of_ssubset (R : Type*) [Ring R] {A B : Finset α}
    (hAB : A ⊂ B) : ∑ C ∈ chainsFromTo A B, (-1 : R) ^ #C = (-1 : R) ^ (#(B \ A) - 1) := by
  rw [sum_chainsFromTo_neg_one_pow_card R hAB.le,
    neg_one_pow_of_pos (card_pos.2 (sdiff_nonempty.2 hAB.not_ge)), neg_neg]

/-- Specialization of Part (2) to `A = ∅`. -/
theorem sum_chainsFromTo_empty_neg_one_pow_card (R : Type*) [Ring R] (S : Finset α) :
    ∑ C ∈ chainsFromTo ∅ S, (-1 : R) ^ #C = -(-1 : R) ^ #S := by
  rw [sum_chainsFromTo_neg_one_pow_card R (empty_subset S), sdiff_empty]

private lemma sum_split_chainsFromTo_filter (R : Type*) [Ring R] {A M B : Finset α}
    (hAM : A ⊆ M) (hMB : M ⊆ B) {F₁ F₂ : Finset (Finset α)}
    (hF₁ : F₁ ⊆ Icc A M) (hF₂ : F₂ ⊆ Icc M B) :
    ∑ C ∈ (chainsFromTo A B).filter (fun C ↦ M ∈ C ∧ F₁ ⊆ C ∧ F₂ ⊆ C), (-1 : R) ^ #C =
      -((∑ L ∈ (chainsFromTo A M).filter (F₁ ⊆ ·), (-1 : R) ^ #L) *
        (∑ K ∈ (chainsFromTo M B).filter (F₂ ⊆ ·), (-1 : R) ^ #K)) := by
  let e0 := splitChainsFromToAtEquiv hAM hMB
  let e1 : {C // C ∈ (chainsFromTo A B).filter (fun C ↦ M ∈ C ∧ F₁ ⊆ C ∧ F₂ ⊆ C)} ≃
      {C // (C ∈ chainsFromTo A B ∧ F₁ ⊆ C ∧ F₂ ⊆ C) ∧ M ∈ C} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp only [mem_filter]; tauto
  let e2 : {C // (C ∈ chainsFromTo A B ∧ F₁ ⊆ C ∧ F₂ ⊆ C) ∧ M ∈ C} ≃
      {L // L ∈ (chainsFromTo A M).filter (F₁ ⊆ ·)} ×
        {K // K ∈ (chainsFromTo M B).filter (F₂ ⊆ ·)} :=
    mkSplitEquiv
      (fun ⟨hCm, h1, h2⟩ hMC ↦
        ⟨mem_filter.2 ⟨(e0 ⟨_, hCm, hMC⟩).1.property,
          fun _ hX ↦ mem_filter.2 ⟨h1 hX, (mem_Icc.1 (hF₁ hX)).2⟩⟩,
         mem_filter.2 ⟨(e0 ⟨_, hCm, hMC⟩).2.property,
          fun _ hX ↦ mem_filter.2 ⟨h2 hX, (mem_Icc.1 (hF₂ hX)).1⟩⟩⟩)
      (fun hL hK ↦ let ⟨hLm, h1⟩ := mem_filter.1 hL; let ⟨hKm, h2⟩ := mem_filter.1 hK
        let hi := (e0.symm (⟨_, hLm⟩, ⟨_, hKm⟩)).property
        ⟨⟨hi.1, h1.trans subset_union_left, h2.trans subset_union_right⟩, hi.2⟩)
      (fun h ↦ (mem_chainsFromTo.1 h.1).2.1)
      (fun hL ↦ ⟨fun _ hX ↦ ((mem_chainsFromTo.1 (mem_filter.1 hL).1).1 _ hX).2,
        (mem_chainsFromTo.1 (mem_filter.1 hL).1).2.2.2⟩)
      (fun hK ↦ ⟨fun _ hX ↦ ((mem_chainsFromTo.1 (mem_filter.1 hK).1).1 _ hX).1,
        (mem_chainsFromTo.1 (mem_filter.1 hK).1).2.2.1⟩)
  exact sum_neg_one_pow_of_splitEquiv R (e1.trans e2) fun p ↦
    card_splitChainsFromToAtEquiv hAM hMB
      (⟨p.1.val, (mem_filter.1 p.1.property).1⟩, ⟨p.2.val, (mem_filter.1 p.2.property).1⟩)

/-- Single-pivot factorization of alternating chain sums over `chainsFromTo A B`. -/
theorem sum_chainsFromTo_mem_neg_one_pow_card (R : Type*) [Ring R] {A M B : Finset α}
    (hAM : A ⊆ M) (hMB : M ⊆ B) :
    ∑ C ∈ (chainsFromTo A B).filter (M ∈ ·), (-1 : R) ^ #C =
      -((∑ L ∈ chainsFromTo A M, (-1 : R) ^ #L) * (∑ K ∈ chainsFromTo M B, (-1 : R) ^ #K)) :=
  sum_neg_one_pow_of_splitEquiv R
    ((Equiv.subtypeEquivRight fun _ ↦ mem_filter).trans (splitChainsFromToAtEquiv hAM hMB))
    (card_splitChainsFromToAtEquiv hAM hMB)

/-- Single-pivot factorization of alternating chain sums over `chainsWithMinMem x₀ S`. -/
theorem sum_chainsWithMinMem_mem_neg_one_pow_card (R : Type*) [Ring R] {x₀ : α} {M S : Finset α}
    (hxM : x₀ ∈ M) (hMS : M ⊆ S) :
    ∑ C ∈ (chainsWithMinMem x₀ S).filter (M ∈ ·), (-1 : R) ^ #C =
      -((∑ L ∈ chainsWithMinMem x₀ M, (-1 : R) ^ #L) * (∑ K ∈ chainsFromTo M S, (-1 : R) ^ #K)) :=
  sum_neg_one_pow_of_splitEquiv R
    ((Equiv.subtypeEquivRight fun _ ↦ mem_filter).trans (splitChainsWithMinMemAtEquiv hxM hMS))
    (card_splitChainsWithMinMemAtEquiv hxM hMS)

/-- **Interval superset alternating chain-sum identity**: for any chain $F \subseteq [A, B]$,
$\sum_{C \in \mathcal{C}_{[A, B]},\, F \subseteq C} (-1)^{|C|} = -(-1)^{|B \setminus A|}$. -/
theorem sum_chainsFromTo_superset_neg_one_pow_card (R : Type*) [Ring R] {A B : Finset α}
    (hAB : A ⊆ B) {F : Finset (Finset α)} (hFsub : F ⊆ Icc A B)
    (hFchain : IsChain (· ⊆ ·) (F : Set (Finset α))) :
    ∑ C ∈ (chainsFromTo A B).filter (F ⊆ ·), (-1 : R) ^ #C = -(-1 : R) ^ #(B \ A) := by
  induction hk : #F using Nat.strong_induction_on generalizing A B F with
  | ind k ih =>
    by_cases hFe : F = ∅
    · subst hFe
      simpa only [empty_subset, filter_true] using sum_chainsFromTo_neg_one_pow_card R hAB
    · obtain ⟨M, hMF⟩ := ne_empty_iff_nonempty.1 hFe
      obtain ⟨hAM, hMB⟩ := mem_Icc.1 (hFsub hMF)
      let F₁ := F.filter (· ⊂ M); let F₂ := F.filter (M ⊂ ·)
      have hF₁s : F₁ ⊆ Icc A M := fun _ h ↦
        mem_Icc.2 ⟨(mem_Icc.1 (hFsub (mem_filter.1 h).1)).1, (mem_filter.1 h).2.le⟩
      have hF₂s : F₂ ⊆ Icc M B := fun _ h ↦
        mem_Icc.2 ⟨(mem_filter.1 h).2.le, (mem_Icc.1 (hFsub (mem_filter.1 h).1)).2⟩
      have hlt : ∀ {P : Finset α → Prop} [DecidablePred P], ¬ P M → #(F.filter P) < k :=
        fun hP ↦ hk ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _,
          fun h ↦ hP (mem_filter.1 (Eq.mp (congrArg (M ∈ ·) h.symm) hMF)).2⟩)
      have hfilt : (chainsFromTo A B).filter (F ⊆ ·) =
          (chainsFromTo A B).filter (fun C ↦ M ∈ C ∧ F₁ ⊆ C ∧ F₂ ⊆ C) := by
        ext C; simp only [mem_filter]
        exact ⟨fun ⟨hC, hFC⟩ ↦ ⟨hC, hFC hMF, (filter_subset _ _).trans hFC,
          (filter_subset _ _).trans hFC⟩, fun ⟨hC, hMC, h1, h2⟩ ↦ ⟨hC, fun X hXF ↦
          if hXM : X = M then hXM ▸ hMC else (hFchain hXF hMF hXM).elim
            (fun h ↦ h1 (mem_filter.2 ⟨hXF, lt_of_le_of_ne h hXM⟩))
            (fun h ↦ h2 (mem_filter.2 ⟨hXF, lt_of_le_of_ne h (Ne.symm hXM)⟩))⟩⟩
      have hcard : #(M \ A) + #(B \ M) = #(B \ A) := by
        have := card_le_card hAM; have := card_le_card hMB
        simp only [card_sdiff_of_subset, hAM, hMB, hAB]; omega
      rw [hfilt, sum_split_chainsFromTo_filter R hAM hMB hF₁s hF₂s,
        ih #F₁ (hlt (lt_irrefl M)) hAM hF₁s (hFchain.mono (coe_subset.2 (filter_subset _ _))) rfl,
        ih #F₂ (hlt (lt_irrefl M)) hMB hF₂s (hFchain.mono (coe_subset.2 (filter_subset _ _))) rfl,
        neg_mul_neg, ← pow_add, hcard]

/-- **Alternating chain-sum identity over subchain extensions (Part (3))**: for any nonempty chain
$F \subseteq [\{x_0\}, S]$, $\sum_{C \in \mathcal{C}_{x_0}(S),\, F \subseteq C} (-1)^{|C|}$ equals
$(-1)^{|S|}$ if $\min(F) = \{x_0\}$ and $0$ otherwise. -/
theorem sum_chainsWithMinMem_superset_neg_one_pow_card (R : Type*) [Ring R] {x₀ : α}
    {S : Finset α} {F : Finset (Finset α)} (hF : F.Nonempty) (hFsub : F ⊆ Icc {x₀} S)
    (hFchain : IsChain (· ⊆ ·) (F : Set (Finset α))) :
    ∑ C ∈ (chainsWithMinMem x₀ S).filter (F ⊆ ·), (-1 : R) ^ #C =
      if chainMin F hF = {x₀} then (-1 : R) ^ #S else 0 := by
  have hMF : chainMin F hF ∈ F := chainMin_mem hF hFchain
  obtain ⟨hxM, hMS⟩ := mem_Icc.1 (hFsub hMF)
  split_ifs with hmin
  · have hxS : {x₀} ⊆ S := hxM.trans hMS
    have hfilt : (chainsWithMinMem x₀ S).filter (F ⊆ ·) = (chainsFromTo {x₀} S).filter (F ⊆ ·) := by
      ext C; simp only [mem_filter, mem_chainsWithMinMem, mem_chainsFromTo, singleton_subset_iff]
      exact ⟨fun ⟨⟨hsub, hc, hS⟩, hFC⟩ ↦ ⟨⟨hsub, hc, hFC (hmin ▸ hMF), hS⟩, hFC⟩,
        fun ⟨⟨hsub, hc, _, hS⟩, hFC⟩ ↦ ⟨⟨hsub, hc, hS⟩, hFC⟩⟩
    rw [hfilt, sum_chainsFromTo_superset_neg_one_pow_card R hxS hFsub hFchain]
    have hcard : #(S \ {x₀}) + 1 = #S := by
      have : 1 ≤ #S := card_pos.2 ⟨x₀, singleton_subset_iff.1 hxS⟩
      rw [card_sdiff_of_subset hxS, card_singleton]; omega
    rw [← mul_neg_one, ← pow_succ, hcard]
  · have hS : S ≠ {x₀} := fun heq ↦ hmin (Subset.antisymm (heq ▸ hMS) hxM)
    have hxF : {x₀} ∉ F := fun hm ↦
      hmin (chainMin_eq_of_mem hF hm fun _ h ↦ (mem_Icc.1 (hFsub h)).1)
    rw [sum_neg_one_pow_eq_neg_weight R fun _ hC ↦
      card_pos_of_mem_chainsWithMinMem (mem_filter.1 hC).1]
    change -(PosetChain.chainSetWeight R ((chainsWithMinMem x₀ S).filter (F ⊆ ·))) = 0
    rw [chainSetWeight_chainsWithMinMem_filter_eq_zero R hS hxF, neg_zero]

/-- Unconditional form of Part (3) for any nonempty `F : Finset (Finset α)`. -/
theorem sum_chainsWithMinMem_superset_neg_one_pow_card_eq_ite (R : Type*) [Ring R]
    (x₀ : α) (S : Finset α) {F : Finset (Finset α)} (hF : F.Nonempty) :
    ∑ C ∈ (chainsWithMinMem x₀ S).filter (F ⊆ ·), (-1 : R) ^ #C =
      if F ⊆ Icc {x₀} S ∧ IsChain (· ⊆ ·) (F : Set (Finset α)) ∧ {x₀} ∈ F then
        (-1 : R) ^ #S else 0 := by
  split_ifs with h
  · rcases h with ⟨hFsub, hFchain, hxF⟩
    rw [sum_chainsWithMinMem_superset_neg_one_pow_card R hF hFsub hFchain,
      ite_eq_left (chainMin_eq_of_mem hF hxF fun _ hX ↦ (mem_Icc.1 (hFsub hX)).1)]
  · by_cases hv : F ⊆ Icc {x₀} S ∧ IsChain (· ⊆ ·) (F : Set (Finset α))
    · have hne : chainMin F hF ≠ {x₀} := fun heq ↦ h ⟨hv.1, hv.2, heq ▸ chainMin_mem hF hv.2⟩
      rw [sum_chainsWithMinMem_superset_neg_one_pow_card R hF hv.1 hv.2, ite_eq_right hne]
    · suffices (chainsWithMinMem x₀ S).filter (F ⊆ ·) = ∅ by rw [this, sum_empty]
      refine eq_empty_iff_forall_notMem.2 fun _ hC ↦ ?_
      rcases mem_filter.1 hC with ⟨hCm, hFC⟩; rcases mem_chainsWithMinMem.1 hCm with ⟨hsub, hc, _⟩
      exact hv ⟨fun _ hX ↦ mem_Icc.2 ⟨singleton_subset_iff.2 (hsub _ (hFC hX)).1,
        (hsub _ (hFC hX)).2⟩, hc.mono (coe_subset.2 hFC)⟩

/-- Full-lattice specialization of Part (3) on `Finset.univ` of a finite type `α`. -/
theorem sum_chainsWithMinMem_univ_superset_neg_one_pow_card (R : Type*) [Ring R] [Fintype α]
    {x₀ : α} {F : Finset (Finset α)} (hF : F.Nonempty) (hFsub : F ⊆ Icc {x₀} univ)
    (hFchain : IsChain (· ⊆ ·) (F : Set (Finset α))) :
    ∑ C ∈ (chainsWithMinMem x₀ univ).filter (F ⊆ ·), (-1 : R) ^ #C =
      if chainMin F hF = {x₀} then (-1 : R) ^ Fintype.card α else 0 := by
  rw [sum_chainsWithMinMem_superset_neg_one_pow_card R hF hFsub hFchain, card_univ]

end AlternatingSums

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness on `Finset (Fin 3)` verifying Parts (1), (2), and all four boundary regimes
of Part (3) (`chainMin F = {0}` vs `{0} ⊂ chainMin F`, `chainMax F = univ` vs `chainMax F ⊂ univ`).
-/
theorem fin3_alternating_sums_witness :
    let F₁ : Finset (Finset (Fin 3)) := {{0}, {0, 1}}
    let F₂ : Finset (Finset (Fin 3)) := {{0}, univ}
    let F₃ : Finset (Finset (Fin 3)) := {{0, 1}}
    let F₄ : Finset (Finset (Fin 3)) := {{0, 1}, univ}
    Nontrivial (Finset (Fin 3)) ∧
      (∑ C ∈ chainsWithMinMem (0 : Fin 3) {0}, (-1 : ℤ) ^ #C = -1) ∧
      (∑ C ∈ chainsWithMinMem (0 : Fin 3) univ, (-1 : ℤ) ^ #C = 0) ∧
      (∑ C ∈ chainsFromTo (∅ : Finset (Fin 3)) univ, (-1 : ℤ) ^ #C = 1) ∧
      (∑ C ∈ chainsFromTo ({0} : Finset (Fin 3)) {0}, (-1 : ℤ) ^ #C = -1) ∧
      (∑ C ∈ (chainsWithMinMem (0 : Fin 3) univ).filter (F₁ ⊆ ·), (-1 : ℤ) ^ #C = -1) ∧
      (∑ C ∈ (chainsWithMinMem (0 : Fin 3) univ).filter (F₂ ⊆ ·), (-1 : ℤ) ^ #C = -1) ∧
      (∑ C ∈ (chainsWithMinMem (0 : Fin 3) univ).filter (F₃ ⊆ ·), (-1 : ℤ) ^ #C = 0) ∧
      (∑ C ∈ (chainsWithMinMem (0 : Fin 3) univ).filter (F₄ ⊆ ·), (-1 : ℤ) ^ #C = 0) := by
  refine ⟨⟨∅, univ, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [sum_chainsWithMinMem_neg_one_pow_card]; decide)
    | (rw [sum_chainsFromTo_empty_neg_one_pow_card]; decide)
    | (rw [sum_chainsFromTo_neg_one_pow_card ℤ Subset.rfl]; decide)
    | (rw [sum_chainsWithMinMem_superset_neg_one_pow_card_eq_ite ℤ 0 univ (by decide)]; decide)

/-- Concrete non-vacuity and non-tautology witness for `IsOrderedPartition`,
`IsOrderedPartitionFrom`, and `prefixUnions` on `Fin 3`. -/
theorem fin3_orderedPartition_witness :
    (∃ L : List (Finset (Fin 3)), IsOrderedPartitionFrom (0 : Fin 3) univ L ∧
      prefixUnions L = {{0}, {0, 1}, univ} ∧ #(prefixUnions L) = 3) ∧
      (∃ L : List (Finset (Fin 3)), IsOrderedPartition (univ : Finset (Fin 3)) L ∧
        ¬ IsOrderedPartitionFrom (0 : Fin 3) univ L) ∧
      (∃ L : List (Finset (Fin 3)), ¬ IsOrderedPartition (univ : Finset (Fin 3)) L) :=
  ⟨⟨[{0}, {1}, {2}], by decide, by decide, by decide⟩,
    ⟨[{1}, {0, 2}], by decide, by decide⟩,
    ⟨[{0}, {0, 1, 2}], by decide⟩⟩

end Witnesses

end BooleanChain
