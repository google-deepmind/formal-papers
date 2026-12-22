module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareRefl

@[expose] public section

/-!
# Branch 2B ($\rho_n = \alpha$) Club Construction and Peeling Engine for $\Box_\kappa$ in $L$

This file establishes:
1. Basic ordinal-segment and finite-parameter hull helpers (`ordSeg`, `ordListSet`,
   `ordListToTuple_mem_of_isSigma1SubA`, `exists_strictly_decreasing_list`, and
   `exists_cofinal_nat_seq_of_cofinal_ordListSet`).
2. The reusable **Ordinal Peeling Engine** (`IsCofinalInLevel`, `peelList`, `peelOrd`,
   `peelStop`) and the **Continuous Monotone Club Lemma** (`mono_cont_image_club`), shared by
   both Branch 2B ($\rho_n = \alpha$) and Branch 2A ($\alpha < \rho_n$).
3. The canonical Branch 2B drop-stage parameter (`dropStage`, `dropGenList`) and its exact
   reflection (`dropGenList_eq_of_emb`).
4. The complete Branch 2B club `branch2BClub α` and its verification (`branch2BClub_spec`),
   including eventual coherence via `branch2B_reflection_eq` and `branch2B_reflection_lt`.
-/

namespace ZFSet

universe u

open Order Ordinal

/-! ### 1. Ordinal Segments, Parameter Lists, and Countability of Finite-Parameter Hulls -/

/-- Set of von Neumann ordinals strictly below `θ`. -/
def ordSeg (θ : Ordinal.{u}) : Set ZFSet.{u} :=
  {z : ZFSet.{u} | ∃ ξ < θ, z = ξ.toZFSet}

/-- Set of von Neumann ordinals listed in `p`. -/
def ordListSet (p : List Ordinal.{u}) : Set ZFSet.{u} :=
  {z : ZFSet.{u} | ∃ o ∈ p, z = o.toZFSet}

@[simp] theorem ordSeg_zero : ordSeg (0 : Ordinal.{u}) = ∅ := by
  ext z; simp [ordSeg]

@[simp] theorem ordListSet_nil : ordListSet ([] : List Ordinal.{u}) = ∅ := by
  ext z; simp [ordListSet]

theorem ordSeg_mono {θ₁ θ₂ : Ordinal.{u}} (h : θ₁ ≤ θ₂) : ordSeg θ₁ ⊆ ordSeg θ₂ := by
  rintro z ⟨ξ, hξ, rfl⟩; exact ⟨ξ, hξ.trans_le h, rfl⟩

theorem ordListSet_subset_of_subset {p q : List Ordinal.{u}} (h : ∀ o ∈ p, o ∈ q) :
    ordListSet p ⊆ ordListSet q := by
  rintro z ⟨o, ho, rfl⟩; exact ⟨o, h o ho, rfl⟩

theorem ordSeg_succ (γ : Ordinal.{u}) :
    ordSeg (γ + 1) = ordSeg γ ∪ {γ.toZFSet} := by
  ext z; simp only [ordSeg, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hξ
    rcases hξ.lt_or_eq with hlt | rfl
    · exact Or.inl ⟨ξ, hlt, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨ξ, hξ, rfl⟩ | rfl)
    · exact ⟨ξ, hξ.trans (Order.succ_eq_add_one γ ▸ Order.lt_succ γ), rfl⟩
    · exact ⟨γ, Order.succ_eq_add_one γ ▸ Order.lt_succ γ, rfl⟩

theorem ordSeg_succ_union (γ : Ordinal.{u}) (p : List Ordinal.{u}) :
    ordSeg (γ + 1) ∪ ordListSet p = ordSeg γ ∪ ordListSet (γ :: p) := by
  ext z
  simp only [ordSeg_succ, ordListSet, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, List.mem_cons]
  constructor
  · rintro ((h | rfl) | ⟨o, ho, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨γ, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨o, Or.inr ho, rfl⟩
  · rintro (h | ⟨o, rfl | ho, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨o, ho, rfl⟩

theorem ordSeg_of_isSuccLimit {lam : Ordinal.{u}} (hLim : IsSuccLimit lam) :
    ordSeg lam = ⋃ ξ : Set.Iio lam, ordSeg ξ.val := by
  ext z; simp only [ordSeg, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have h1 : ζ + 1 < lam := Order.succ_eq_add_one ζ ▸ hLim.succ_lt hζ
    have h2 : ζ < ζ + 1 := Order.succ_eq_add_one ζ ▸ Order.lt_succ ζ
    exact ⟨⟨ζ + 1, h1⟩, ζ, h2, rfl⟩
  · rintro ⟨⟨ξ, hξ⟩, ζ, hζξ, rfl⟩
    exact ⟨ζ, hζξ.trans hξ, rfl⟩

theorem strictHullA_ordSeg_union_eq_iUnion {ρ lam : Ordinal.{u}} {A P : Set ZFSet.{u}}
    (hLim : IsSuccLimit lam) :
    StrictHullA ρ A (ordSeg lam ∪ P) =
      ⋃ ξ : Set.Iio lam, StrictHullA ρ A (ordSeg ξ.val ∪ P) := by
  let hNE : Nonempty (Set.Iio lam) := ⟨⟨0, hLim.bot_lt⟩⟩
  have hU : ordSeg lam ∪ P = ⋃ ξ : Set.Iio lam, (ordSeg ξ.val ∪ P) := by
    rw [ordSeg_of_isSuccLimit hLim]
    ext z; simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun ⟨ξ, hξ⟩ ↦ ⟨ξ, Or.inl hξ⟩) (fun hP ↦ ⟨⟨0, hLim.bot_lt⟩, Or.inr hP⟩),
      fun ⟨ξ, h⟩ ↦ h.elim (fun hξ ↦ Or.inl ⟨ξ, hξ⟩) Or.inr⟩
  rw [hU]
  exact @strictHullA_iUnion_directed _ _ _ hNE _ fun a b ↦
    ⟨⟨max a.val b.val, show max a.val b.val < lam from max_lt a.property b.property⟩,
      Set.union_subset_union_left _ (ordSeg_mono (le_max_left _ _)),
      Set.union_subset_union_left _ (ordSeg_mono (le_max_right _ _))⟩

/-- Any `IsSigma1SubA` submodel containing `jensen 1` is closed under `ordListToTuple`. -/
theorem ordListToTuple_mem_of_isSigma1SubA {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hH : IsSigma1SubA ρ A H) (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H) :
    ∀ {q : List Ordinal.{u}}, (∀ o ∈ q, o.toZFSet ∈ H) → ordListToTuple q ∈ H
  | [], _ => hJ1 ∅ (isRudClosedSet_jensen_of_pos zero_lt_one).empty_mem
  | a :: rest, hq => by
    have haH : a.toZFSet ∈ H := hq a (List.mem_cons_self ..)
    have hrH : ordListToTuple rest ∈ H :=
      ordListToTuple_mem_of_isSigma1SubA hρ hH hJ1 fun o ho ↦ hq o (List.mem_cons_of_mem a ho)
    have hPairJ : pair a.toZFSet (ordListToTuple rest) ∈ jensen ρ :=
      (isRudClosedSet_jensen_of_pos hρ).pair_mem (hH.1 _ haH) (hH.1 _ hrH)
    let φ : Delta0A 3 := d0AEqPair.mapVars ![2, 0, 1]
    have hφ : ∀ w : ZFSet.{u}, φ.Eval A (Fin.snoc ![a.toZFSet, ordListToTuple rest] w) ↔
        w = pair a.toZFSet (ordListToTuple rest) := by
      intro w
      have hV : Fin.snoc ![a.toZFSet, ordListToTuple rest] w ∘ ![(2 : Fin 3), 0, 1] =
          ![w, a.toZFSet, ordListToTuple rest] :=
        funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl
      rw [Delta0A.mapVars_eval, hV, eval_d0A_eq_pair]
    obtain ⟨w, hwH, hwEv⟩ := hH.2 2 φ ![a.toZFSet, ordListToTuple rest]
      (fun i ↦ by match i with | 0 => exact haH | 1 => exact hrH)
      ⟨pair a.toZFSet (ordListToTuple rest), hPairJ, (hφ _).mpr rfl⟩
    rw [ordListToTuple_cons, ← (hφ w).mp hwEv]
    exact hwH

/-- Inserting an ordinal into a strictly decreasing list while preserving strict decrease and
exact element membership. -/
private noncomputable def insertDesc (a : Ordinal.{u}) : List Ordinal.{u} → List Ordinal.{u}
  | [] => [a]
  | b :: rest =>
    if a > b then a :: b :: rest
    else if a = b then b :: rest
    else b :: insertDesc a rest

private lemma insertDesc_mem (a : Ordinal.{u}) :
    ∀ l : List Ordinal.{u}, ∀ o : Ordinal.{u}, o ∈ insertDesc a l ↔ o = a ∨ o ∈ l
  | [], o => by simp [insertDesc]
  | b :: rest, o => by
    simp only [insertDesc]
    split_ifs with h1 h2
    · simp only [List.mem_cons]
    · subst h2; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, insertDesc_mem a rest o]; tauto

private lemma insertDesc_pairwise (a : Ordinal.{u}) :
    ∀ {l : List Ordinal.{u}}, l.Pairwise (· > ·) → (insertDesc a l).Pairwise (· > ·)
  | [], _ => by simp [insertDesc]
  | b :: rest, hl => by
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hl
    simp only [insertDesc]
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨fun o ho ↦ ?_, hl⟩
      rcases List.mem_cons.mp ho with rfl | hmem
      · exact h1
      · exact (hHead o hmem).trans h1
    · exact hl
    · have hba : a < b := lt_of_le_of_ne (not_lt.mp h1) h2
      refine List.pairwise_cons.mpr ⟨fun o ho ↦ ?_, insertDesc_pairwise a hTail⟩
      rcases (insertDesc_mem a rest o).mp ho with rfl | hmem
      · exact hba
      · exact hHead o hmem

/-- Every list of ordinals has a strictly decreasing rearrangement with the exact same elements. -/
theorem exists_strictly_decreasing_list :
    ∀ L : List Ordinal.{u}, ∃ Q : List Ordinal.{u}, Q.Pairwise (· > ·) ∧ ∀ o, o ∈ Q ↔ o ∈ L
  | [] => ⟨[], List.Pairwise.nil, fun _ ↦ Iff.rfl⟩
  | a :: rest => by
    obtain ⟨Q, hQpw, hQmem⟩ := exists_strictly_decreasing_list rest
    refine ⟨insertDesc a Q, insertDesc_pairwise a hQpw, fun o ↦ ?_⟩
    rw [insertDesc_mem, hQmem, List.mem_cons]

/-- Every element of `StrictHullA ρ A (ordSeg α ∪ P)` already belongs to
`StrictHullA ρ A (ordListSet L ∪ P)` for some finite list `L` of ordinals `< α`. -/
theorem exists_list_strictHullA_ordSeg_union {ρ α : Ordinal.{u}} {A P : Set ZFSet.{u}}
    {y : ZFSet.{u}} (hy : y ∈ StrictHullA ρ A (ordSeg α ∪ P)) :
    ∃ L : List Ordinal.{u}, (∀ o ∈ L, o < α) ∧
      y ∈ StrictHullA ρ A (ordListSet L ∪ P) := by
  classical
  obtain ⟨hyJ, m, φ, xs, hxs, u, huJ, hev⟩ := hy
  let pick : Fin m → List Ordinal.{u} := fun i ↦
    if h : ∃ ξ < α, xs i = ξ.toZFSet then [Classical.choose h] else []
  let L : List Ordinal.{u} := (List.finRange m).flatMap pick
  refine ⟨L, ?_, hyJ, m, φ, xs, fun i ↦ ⟨?_, (hxs i).2⟩, u, huJ, hev⟩
  · intro o ho
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ho
    simp only [pick] at hi
    split_ifs at hi with h
    · rw [List.mem_singleton.mp hi]; exact (Classical.choose_spec h).1
    · exact (List.not_mem_nil hi).elim
  · rcases (hxs i).1 with hOrd | hP
    · left
      have hOrd' : ∃ ξ < α, xs i = ξ.toZFSet := hOrd
      refine ⟨Classical.choose hOrd', ?_, (Classical.choose_spec hOrd').2⟩
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      simp [pick, hOrd']
    · exact Or.inr hP

/-- Recursive natural-number coding of `Delta0A n` formulas (for countability). -/
def Delta0A.toNatCode : {n : ℕ} → Delta0A n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .eq i j => Nat.pair 1 (Nat.pair i.val j.val)
  | _, .mem i j => Nat.pair 2 (Nat.pair i.val j.val)
  | _, .pred i => Nat.pair 3 i.val
  | _, .imp φ₁ φ₂ => Nat.pair 4 (Nat.pair φ₁.toNatCode φ₂.toNatCode)
  | _, .bdAll b ψ => Nat.pair 5 (Nat.pair b.val ψ.toNatCode)

theorem Delta0A.toNatCode_injective :
    ∀ {n : ℕ} {φ₁ φ₂ : Delta0A n}, φ₁.toNatCode = φ₂.toNatCode → φ₁ = φ₂
  | _, .falsum, .falsum, _ => rfl
  | _, .eq i₁ j₁, .eq i₂ j₂, h => by
    have h1 := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2)
    rw [Fin.ext h1.1, Fin.ext h1.2]
  | _, .mem i₁ j₁, .mem i₂ j₂, h => by
    have h1 := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2)
    rw [Fin.ext h1.1, Fin.ext h1.2]
  | _, .pred i₁, .pred i₂, h => by
    rw [Fin.ext (Nat.pair_eq_pair.mp h).2]
  | _, .imp φ₁ ψ₁, .imp φ₂ ψ₂, h => by
    have h1 := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    rw [Delta0A.toNatCode_injective h1.1, Delta0A.toNatCode_injective h1.2]
  | _, .bdAll b₁ ψ₁, .bdAll b₂ ψ₂, h => by
    have h1 := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    rw [Fin.ext h1.1, Delta0A.toNatCode_injective h1.2]
  | _, .falsum, .eq _ _, h | _, .falsum, .mem _ _, h | _, .falsum, .pred _, h
  | _, .falsum, .imp _ _, h | _, .falsum, .bdAll _ _, h
  | _, .eq _ _, .falsum, h | _, .eq _ _, .mem _ _, h | _, .eq _ _, .pred _, h
  | _, .eq _ _, .imp _ _, h | _, .eq _ _, .bdAll _ _, h
  | _, .mem _ _, .falsum, h | _, .mem _ _, .eq _ _, h | _, .mem _ _, .pred _, h
  | _, .mem _ _, .imp _ _, h | _, .mem _ _, .bdAll _ _, h
  | _, .pred _, .falsum, h | _, .pred _, .eq _ _, h | _, .pred _, .mem _ _, h
  | _, .pred _, .imp _ _, h | _, .pred _, .bdAll _ _, h
  | _, .imp _ _, .falsum, h | _, .imp _ _, .eq _ _, h | _, .imp _ _, .mem _ _, h
  | _, .imp _ _, .pred _, h | _, .imp _ _, .bdAll _ _, h
  | _, .bdAll _ _, .falsum, h | _, .bdAll _ _, .eq _ _, h | _, .bdAll _ _, .mem _ _, h
  | _, .bdAll _ _, .pred _, h | _, .bdAll _ _, .imp _ _, h =>
    False.elim (by simpa [Delta0A.toNatCode] using (Nat.pair_eq_pair.mp h).1)

/-- If `StrictHullA ρ A (ordListSet p)` contains ordinals cofinal in `lam` (`0 < lam`), then
`lam` admits a cofinal `ℕ`-sequence. -/
theorem exists_cofinal_nat_seq_of_cofinal_ordListSet {ρ lam : Ordinal.{u}} {A : Set ZFSet.{u}}
    {p : List Ordinal.{u}} (hlam : 0 < lam)
    (hCof : ∀ ξ < lam, ∃ η < lam, ξ ≤ η ∧ η.toZFSet ∈ StrictHullA ρ A (ordListSet p)) :
    ∃ g : ℕ → Ordinal.{u}, (∀ n, g n < lam) ∧ ∀ ξ < lam, ∃ n, ξ ≤ g n := by
  classical
  let I := Σ m : ℕ, Delta0A (m + 2) × (Fin m → Fin p.length)
  have hCountD : ∀ k : ℕ, Countable (Delta0A k) :=
    fun k ↦ Function.Injective.countable (f := Delta0A.toNatCode (n := k))
      fun _ _ h ↦ Delta0A.toNatCode_injective h
  have hCountI : Countable I :=
    @instCountableSigma ℕ (fun m ↦ Delta0A (m + 2) × (Fin m → Fin p.length)) _ fun m ↦
      @instCountableProd _ _ (hCountD (m + 2)) inferInstance
  have hNE : Nonempty I := ⟨⟨0, Delta0A.falsum, Fin.elim0⟩⟩
  obtain ⟨e, heSurj⟩ := @exists_surjective_nat I hNE hCountI
  let P : I → Ordinal.{u} → Prop := fun c η ↦
    η < lam ∧ η.toZFSet ∈ jensen ρ ∧
      ∃ u ∈ jensen ρ,
        (unifDelta0A.{u} c.2.1).Eval A
          (Fin.snoc (Fin.snoc (fun i : Fin c.1 ↦ (p.get (c.2.2 i)).toZFSet) η.toZFSet) u)
  let val : I → Ordinal.{u} := fun c ↦ if h : ∃ η, P c η then Classical.choose h else 0
  refine ⟨fun n ↦ val (e n), fun n ↦ ?_, fun ξ hξ ↦ ?_⟩
  · simp only [val]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hlam
  · obtain ⟨η, hηlam, hξη, hyJ, m, φ, xs, hxs, u, huJ, hev⟩ := hCof ξ hξ
    have hIdx : ∀ i : Fin m, ∃ j : Fin p.length, xs i = (p.get j).toZFSet := fun i ↦ by
      obtain ⟨o, hop, hEq⟩ := (hxs i).1
      obtain ⟨j, hj⟩ := List.get_of_mem hop
      exact ⟨j, hj.symm ▸ hEq⟩
    choose idx hidx using hIdx
    let c : I := ⟨m, φ, idx⟩
    have hxsEq : xs = fun i ↦ (p.get (c.2.2 i)).toZFSet := funext hidx
    have hPη : P c η := ⟨hηlam, hyJ, u, huJ, hxsEq ▸ hev⟩
    obtain ⟨n, hn⟩ := heSurj c
    refine ⟨n, ?_⟩
    dsimp only
    rw [hn]
    have hEx : ∃ η', P c η' := ⟨η, hPη⟩
    simp only [val, hEx, ↓reduceDIte]
    have hCh := Classical.choose_spec hEx
    have hEqZF : (Classical.choose hEx).toZFSet = η.toZFSet := by
      obtain ⟨_, hChJ, u', hu'J, hev'⟩ := hCh
      exact unifDelta0A_unique φ hu'J huJ hev' (hxsEq ▸ hev)
    rw [Ordinal.toZFSet_injective hEqZF]
    exact hξη

/-- Club properties for the range of a strictly monotone cofinal `ℕ`-sequence of `IsMultIndec`
ordinals `< α` (has no limit points `< α`, so closedness and coherence hold vacuously). -/
theorem natSeqClub_spec {α : Ordinal.{u}} (hωα : Ordinal.omega0 < α)
    {f : ℕ → Ordinal.{u}} (hf : StrictMono f)
    (hfMem : ∀ n, f n < α ∧ IsMultIndec (f n))
    (hfCof : ∀ ξ < α, ∃ n, ξ ≤ f n) :
    Set.range f ⊆ Set.Iio α ∧
    (∀ η ∈ Set.range f, IsMultIndec η) ∧
    (∀ ξ < α, ∃ η ∈ Set.range f, ξ ≤ η) ∧
    (∀ β < α, ¬ IsLimitPoint (Set.range f) β) ∧
    Ordinal.type (· < · : Set.range f → Set.range f → Prop) < Ordinal.lift.{u + 1} α := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (hfMem n).1
  · rintro _ ⟨n, rfl⟩; exact (hfMem n).2
  · intro ξ hξ; obtain ⟨n, hn⟩ := hfCof ξ hξ; exact ⟨f n, ⟨n, rfl⟩, hn⟩
  · intro β hβα hLim
    obtain ⟨n, hn⟩ := hfCof β hβα
    have hEx : ∃ m : ℕ, β ≤ f m := ⟨n, hn⟩
    have hm : β ≤ f (Nat.find hEx) := Nat.find_spec hEx
    rcases hmEq : Nat.find hEx with _ | k
    · rw [hmEq] at hm
      obtain ⟨_, ⟨j, rfl⟩, _, hjβ⟩ := hLim.2 0 hLim.1
      exact (hm.trans (hf.monotone (Nat.zero_le j))).not_gt hjβ
    · rw [hmEq] at hm
      have hk : f k < β := not_le.mp (Nat.find_min hEx (hmEq ▸ Nat.lt_succ_self k))
      obtain ⟨_, ⟨j, rfl⟩, hkj, hjβ⟩ := hLim.2 (f k) hk
      have hjk : k < j := hf.lt_iff_lt.mp hkj
      exact (hm.trans (hf.monotone (Nat.succ_le_of_lt hjk))).not_gt hjβ
  · let idx : Set.range f → ℕ := fun x ↦ Classical.choose (Set.mem_range.mp x.property)
    have hIdx : ∀ x : Set.range f, f (idx x) = x.val := fun x ↦
      Classical.choose_spec (Set.mem_range.mp x.property)
    let emb : ((· < · : Set.range f → Set.range f → Prop) ↪r
        (· < · : Set.Iio (Ordinal.omega0 : Ordinal.{u}) →
          Set.Iio (Ordinal.omega0 : Ordinal.{u}) → Prop)) :=
      ⟨⟨fun x ↦ ⟨(idx x : Ordinal.{u}), Ordinal.natCast_lt_omega0 (idx x)⟩,
        fun x y h ↦ by
          have h1 : idx x = idx y := Nat.cast_injective (congrArg Subtype.val h)
          exact Subtype.ext (by rw [← hIdx x, ← hIdx y, h1])⟩,
        fun {x y} ↦ by
          change ((idx x : ℕ) : Ordinal.{u}) < (idx y : ℕ) ↔ x.val < y.val
          rw [Nat.cast_lt, ← hf.lt_iff_lt, hIdx x, hIdx y]⟩
    calc Ordinal.type (· < · : Set.range f → Set.range f → Prop)
      _ ≤ Ordinal.type (· < · : Set.Iio (Ordinal.omega0 : Ordinal.{u}) →
            Set.Iio (Ordinal.omega0 : Ordinal.{u}) → Prop) := emb.ordinal_type_le
      _ = Ordinal.lift.{u + 1} (Ordinal.omega0 : Ordinal.{u}) := by
          rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
      _ < Ordinal.lift.{u + 1} α := Ordinal.lift_lt.mpr hωα

/-! ### 2. General Ordinal Peeling Engine and Continuous Monotone Club Lemma -/

/-- `StrictHullA ρ A Y` is cofinal in level `ρ`, expressed cleanly via `hullSupOrd`. -/
def IsCofinalInLevel (ρ : Ordinal.{u}) (A Y : Set ZFSet.{u}) : Prop :=
  hullSupOrd (StrictHullA ρ A Y) = ρ

theorem isCofinalInLevel_mono {ρ : Ordinal.{u}} {A Y₁ Y₂ : Set ZFSet.{u}}
    (hSub : Y₁ ⊆ Y₂) (h1 : IsCofinalInLevel ρ A Y₁) : IsCofinalInLevel ρ A Y₂ := by
  refine le_antisymm (hullSupOrd_le fun _ hy ↦ hy.1) ?_
  calc ρ = hullSupOrd (StrictHullA ρ A Y₁) := h1.symm
    _ ≤ hullSupOrd (StrictHullA ρ A Y₂) :=
      hullSupOrd_mono (strictHullA_mono hSub) ⟨ρ, fun _ hy ↦ hy.1⟩

/-- At any limit `ρ`, `IsCofinalInLevel ρ A Y` is equivalent to `StrictHullA ρ A Y` containing
ordinals cofinal in `ω * ρ`. -/
theorem isCofinalInLevel_iff_ords {ρ : Ordinal.{u}} {A Y : Set ZFSet.{u}}
    (hLim : IsSuccLimit ρ) :
    IsCofinalInLevel ρ A Y ↔
      ∀ μ < Ordinal.omega0 * ρ, ∃ ν < Ordinal.omega0 * ρ, μ ≤ ν ∧
        ν.toZFSet ∈ StrictHullA ρ A Y := by
  have hρPos : 0 < ρ := hLim.bot_lt
  have hSub := strictHullA_tarskiVaught (A := A) (X := Y) hρPos
  constructor
  · intro hEq μ hμ
    have hμJ : μ.toZFSet ∈ jensen ρ := toZFSet_mem_jensen_iff.mpr hμ
    rw [jensen_of_isSuccLimit hLim, mem_iUnion] at hμJ
    obtain ⟨⟨γ, hγρ⟩, hμγ⟩ := hμJ
    have hμlt : μ < Ordinal.omega0 * γ := toZFSet_mem_jensen_iff.mp hμγ
    obtain ⟨ν, hlo, hhi, hνH⟩ := exists_ord_mem_of_lt_hullSupOrd hρPos hSub (hEq.symm ▸ hγρ)
    exact ⟨ν, hEq ▸ hhi, hμlt.le.trans hlo, hνH⟩
  · intro hCof
    refine le_antisymm (hullSupOrd_le fun _ hy ↦ hy.1) ?_
    by_contra hlt
    have hlt' : hullSupOrd (StrictHullA ρ A Y) < ρ := lt_of_not_ge hlt
    have hμlt : Ordinal.omega0 * hullSupOrd (StrictHullA ρ A Y) < Ordinal.omega0 * ρ :=
      mul_lt_mul_of_pos_left hlt' Ordinal.omega0_pos
    obtain ⟨ν, _, hle, hνH⟩ := hCof _ hμlt
    have hνlt : ν < Ordinal.omega0 * hullSupOrd (StrictHullA ρ A Y) :=
      toZFSet_mem_jensen_iff.mp
        (subset_jensen_hullSupOrd ⟨ρ, fun _ hy ↦ strictHullA_subset_jensen hy⟩ _ hνH)
    exact hνlt.not_ge hle

/-- Least ordinal `θ` such that `StrictHullA ρ A (ordSeg θ ∪ ordListSet p)` is cofinal in `ρ`. -/
noncomputable def minCofinalOrd (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (p : List Ordinal.{u}) :
    Ordinal.{u} :=
  sInf {θ : Ordinal.{u} | IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p)}

/-- Successive parameter lists produced by peeling successor `minCofinalOrd` steps starting
from `p₀`. -/
noncomputable def peelList (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (p₀ : List Ordinal.{u}) :
    ℕ → List Ordinal.{u}
  | 0 => p₀
  | i + 1 => by
    classical
    let p := peelList ρ A p₀ i
    let θ := minCofinalOrd ρ A p
    exact if h : ∃ γ : Ordinal.{u}, θ = γ + 1 then Classical.choose h :: p else p

/-- Ordinal bound `θ_i = minCofinalOrd ρ A (peelList ρ A p₀ i)` at step `i`. -/
noncomputable def peelOrd (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (p₀ : List Ordinal.{u})
    (i : ℕ) : Ordinal.{u} :=
  minCofinalOrd ρ A (peelList ρ A p₀ i)

/-- Peeling stops at step `i` iff `peelOrd ρ A p₀ i` is not a successor ordinal. -/
def IsPeelDone (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (p₀ : List Ordinal.{u}) (i : ℕ) : Prop :=
  ¬ ∃ γ : Ordinal.{u}, peelOrd ρ A p₀ i = γ + 1

theorem peelOrd_mem_cofinal {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀)) :
    ∀ i : ℕ, IsCofinalInLevel ρ A (ordSeg (peelOrd ρ A p₀ i) ∪ ordListSet (peelList ρ A p₀ i)) := by
  classical
  intro i
  induction i with
  | zero => exact csInf_mem (s := {θ | IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀)}) h0
  | succ i ih =>
    have hEx : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet (peelList ρ A p₀ (i + 1))) := by
      simp only [peelList]
      split_ifs with h
      · refine ⟨Classical.choose h, ?_⟩
        rw [← ordSeg_succ_union, ← Classical.choose_spec h]
        exact ih
      · exact ⟨peelOrd ρ A p₀ i, ih⟩
    exact csInf_mem (s := {θ | IsCofinalInLevel ρ A
      (ordSeg θ ∪ ordListSet (peelList ρ A p₀ (i + 1)))}) hEx

theorem peelOrd_succ_le_pred {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀))
    {i : ℕ} {γ : Ordinal.{u}} (hEq : peelOrd ρ A p₀ i = γ + 1) :
    peelList ρ A p₀ (i + 1) = γ :: peelList ρ A p₀ i ∧
    peelOrd ρ A p₀ (i + 1) ≤ γ ∧
    peelOrd ρ A p₀ (i + 1) < peelOrd ρ A p₀ i := by
  classical
  have hEx : ∃ γ' : Ordinal.{u}, minCofinalOrd ρ A (peelList ρ A p₀ i) = γ' + 1 := ⟨γ, hEq⟩
  have hCh : Classical.choose hEx = γ := by
    have h1 : Classical.choose hEx + 1 = γ + 1 := (Classical.choose_spec hEx).symm.trans hEq
    simpa [Order.succ_eq_add_one] using h1
  have hList : peelList ρ A p₀ (i + 1) = γ :: peelList ρ A p₀ i := by
    simp only [peelList, hEx, ↓reduceDIte, hCh]
  have hCof : IsCofinalInLevel ρ A (ordSeg γ ∪ ordListSet (peelList ρ A p₀ (i + 1))) := by
    rw [hList, ← ordSeg_succ_union, ← hEq]
    exact peelOrd_mem_cofinal h0 i
  have hLe : peelOrd ρ A p₀ (i + 1) ≤ γ := csInf_le' hCof
  exact ⟨hList, hLe, hLe.trans_lt (hEq ▸ (Order.succ_eq_add_one γ ▸ Order.lt_succ γ))⟩

theorem exists_isPeelDone {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀)) :
    ∃ k : ℕ, IsPeelDone ρ A p₀ k := by
  by_contra hNo
  push Not at hNo
  have hAnti : ∀ i : ℕ, peelOrd ρ A p₀ (i + 1) < peelOrd ρ A p₀ i := fun i ↦ by
    have hi := hNo i
    simp only [IsPeelDone, not_not] at hi
    obtain ⟨γ, hγ⟩ := hi
    exact (peelOrd_succ_le_pred h0 hγ).2.2
  let S : Set Ordinal.{u} := Set.range (peelOrd ρ A p₀)
  have hNE : S.Nonempty := ⟨peelOrd ρ A p₀ 0, 0, rfl⟩
  obtain ⟨i, hi⟩ := wellFounded_lt.min_mem S hNE
  exact wellFounded_lt.not_lt_min S (x := peelOrd ρ A p₀ (i + 1)) ⟨i + 1, rfl⟩ (hi ▸ hAnti i)

/-- First stopping step of the peeling algorithm. -/
noncomputable def peelStop (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (p₀ : List Ordinal.{u}) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, IsPeelDone ρ A p₀ k then Nat.find h else 0

theorem peelStop_spec {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀)) :
    IsPeelDone ρ A p₀ (peelStop ρ A p₀) ∧
    ∀ i < peelStop ρ A p₀, ¬ IsPeelDone ρ A p₀ i := by
  classical
  have hEx := exists_isPeelDone h0
  simp only [peelStop, hEx, ↓reduceDIte]
  exact ⟨Nat.find_spec hEx, fun i hi ↦ Nat.find_min hEx hi⟩

theorem peelOrd_peelStop_zero_or_limit {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀)) :
    peelOrd ρ A p₀ (peelStop ρ A p₀) = 0 ∨ IsSuccLimit (peelOrd ρ A p₀ (peelStop ρ A p₀)) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (peelOrd ρ A p₀ (peelStop ρ A p₀)) with
      hZ | ⟨γ, hS⟩ | hL
  · exact Or.inl hZ
  · exact False.elim ((peelStop_spec h0).1 ⟨γ, by simpa [Order.succ_eq_add_one] using hS.symm⟩)
  · exact Or.inr hL

private lemma peel_trans_le_stop {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀))
    (R : ℕ → ℕ → Prop) (hRefl : ∀ i, R i i)
    (hStep : ∀ j < peelStop ρ A p₀, ∀ γ : Ordinal.{u}, peelOrd ρ A p₀ j = γ + 1 →
      ∀ i ≤ j, R i j → R i (j + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ peelStop ρ A p₀ → R i j := by
  intro i j hij hj
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hij]; exact hRefl 0
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact hRefl _
    · have hjLt : j < peelStop ρ A p₀ := Nat.lt_of_succ_le hj
      have hNotDone := (peelStop_spec h0).2 j hjLt
      simp only [IsPeelDone, not_not] at hNotDone
      obtain ⟨γ, hγ⟩ := hNotDone
      exact hStep j hjLt γ hγ i (Nat.le_of_lt_succ hlt) (ih (Nat.le_of_lt_succ hlt) hjLt.le)

theorem peelOrd_antitone_le_stop {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ peelStop ρ A p₀) :
    peelOrd ρ A p₀ j ≤ peelOrd ρ A p₀ i :=
  peel_trans_le_stop h0 (fun a b ↦ peelOrd ρ A p₀ b ≤ peelOrd ρ A p₀ a) (fun _ ↦ le_rfl)
    (fun _ _ _ hγ _ _ hPrev ↦ (peelOrd_succ_le_pred h0 hγ).2.2.le.trans hPrev) hij hj

theorem peelList_subset_of_le_stop {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ peelStop ρ A p₀) :
    ∀ o ∈ peelList ρ A p₀ i, o ∈ peelList ρ A p₀ j :=
  peel_trans_le_stop h0 (fun a b ↦ ∀ o ∈ peelList ρ A p₀ a, o ∈ peelList ρ A p₀ b)
    (fun _ _ h ↦ h) (fun _ _ γ hγ _ _ hPrev o ho ↦ by
      rw [(peelOrd_succ_le_pred h0 hγ).1]; exact List.mem_cons_of_mem γ (hPrev o ho)) hij hj

theorem peel_gens_subset_of_le_stop {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ peelStop ρ A p₀) :
    ordSeg (peelOrd ρ A p₀ j) ∪ ordListSet (peelList ρ A p₀ j) ⊆
      ordSeg (peelOrd ρ A p₀ i) ∪ ordListSet (peelList ρ A p₀ i) :=
  peel_trans_le_stop h0 (fun a b ↦ ordSeg (peelOrd ρ A p₀ b) ∪ ordListSet (peelList ρ A p₀ b) ⊆
      ordSeg (peelOrd ρ A p₀ a) ∪ ordListSet (peelList ρ A p₀ a))
    (fun _ ↦ Set.Subset.rfl) (fun j _ _ hγ _ _ hPrev ↦ by
      obtain ⟨hList, hLe, _⟩ := peelOrd_succ_le_pred h0 hγ
      have hStep : ordSeg (peelOrd ρ A p₀ (j + 1)) ∪ ordListSet (peelList ρ A p₀ (j + 1)) ⊆
          ordSeg (peelOrd ρ A p₀ j) ∪ ordListSet (peelList ρ A p₀ j) := by
        rw [hList, hγ, ordSeg_succ_union]
        exact Set.union_subset_union_left _ (ordSeg_mono hLe)
      exact hStep.trans hPrev) hij hj

theorem peelList_lt_bound {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} {p₀ : List Ordinal.{u}}
    (h0 : ∃ θ, IsCofinalInLevel ρ A (ordSeg θ ∪ ordListSet p₀)) {μ : Ordinal.{u}}
    (hp₀ : ∀ o ∈ p₀, o < μ) (hθ₀ : peelOrd ρ A p₀ 0 ≤ μ) :
    ∀ i ≤ peelStop ρ A p₀, ∀ o ∈ peelList ρ A p₀ i, o < μ := by
  intro i hi
  induction i with
  | zero => exact hp₀
  | succ i ih =>
    have hiLt : i < peelStop ρ A p₀ := Nat.lt_of_succ_le hi
    have hNotDone := (peelStop_spec h0).2 i hiLt
    simp only [IsPeelDone, not_not] at hNotDone
    obtain ⟨γ, hγ⟩ := hNotDone
    rw [(peelOrd_succ_le_pred h0 hγ).1]
    intro o ho
    rcases List.mem_cons.mp ho with rfl | hmem
    · have hγlt : o < peelOrd ρ A p₀ i := hγ ▸ (Order.succ_eq_add_one o ▸ Order.lt_succ o)
      exact hγlt.trans_le ((peelOrd_antitone_le_stop h0 (Nat.zero_le i) hiLt.le).trans hθ₀)
    · exact ih hiLt.le o hmem

/-- **Continuous Monotone Club Lemma**: the image `S = f '' Set.Iio γ` of a monotone, continuous
function `f : Ordinal → Ordinal` on a limit ordinal `γ` with `∀ ξ < γ, f ξ < ρ` and
`⨆ ξ : Set.Iio γ, f ξ = ρ` is a club in `ρ` of order type `≤ γ`, and every limit point `β < ρ`
of `S` is attained at a least limit ordinal `lam < γ` with `∀ ξ < lam, f ξ < β` and `f lam = β`.
-/
theorem mono_cont_image_club {f : Ordinal.{u} → Ordinal.{u}} {γ ρ : Ordinal.{u}}
    (hLt : ∀ ξ < γ, f ξ < ρ)
    (hMono : ∀ ξ₁ ξ₂, ξ₁ ≤ ξ₂ → ξ₂ < γ → f ξ₁ ≤ f ξ₂)
    (hCont : ∀ lam < γ, IsSuccLimit lam → f lam = ⨆ ξ : Set.Iio lam, f ξ.val)
    (hSup : (⨆ ξ : Set.Iio γ, f ξ.val) = ρ) :
    let S : Set Ordinal.{u} := f '' Set.Iio γ
    S ⊆ Set.Iio ρ ∧
    (∀ μ < ρ, ∃ η ∈ S, μ ≤ η) ∧
    (∀ β < ρ, IsLimitPoint S β →
      ∃ lam < γ, IsSuccLimit lam ∧ (∀ ξ < lam, f ξ < β) ∧ f lam = β ∧
        S ∩ Set.Iio β = f '' Set.Iio lam) ∧
    Ordinal.type (· < · : S → S → Prop) ≤ Ordinal.lift.{u + 1} γ := by
  classical
  intro S
  have hSub : S ⊆ Set.Iio ρ := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hLt ξ hξ
  have hUnb : ∀ μ < ρ, ∃ η ∈ S, μ ≤ η := by
    intro μ hμ
    by_contra hNo; push Not at hNo
    have hLe : (⨆ ξ : Set.Iio γ, f ξ.val) ≤ μ :=
        ciSup_le' fun ξ ↦ (hNo (f ξ.val) ⟨ξ.val, ξ.property, rfl⟩).le
    rw [hSup] at hLe
    exact hμ.not_ge hLe
  have hLimPt : ∀ β < ρ, IsLimitPoint S β →
      ∃ lam < γ, IsSuccLimit lam ∧ (∀ ξ < lam, f ξ < β) ∧ f lam = β ∧
        S ∩ Set.Iio β = f '' Set.Iio lam := by
    intro β hβρ hLim
    let T : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ < γ ∧ β ≤ f ξ}
    have hTne : T.Nonempty := by
      obtain ⟨_, ⟨ξ, hξγ, rfl⟩, hβle⟩ := hUnb β hβρ
      exact ⟨ξ, hξγ, hβle⟩
    let lam := sInf T
    have hlamMem : lam ∈ T := csInf_mem hTne
    have hlamγ : lam < γ := hlamMem.1
    have hβle : β ≤ f lam := hlamMem.2
    have hLtlam : ∀ ξ < lam, f ξ < β := fun ξ hξlam ↦ by
      by_contra hge
      exact hξlam.not_ge (csInf_le' (s := T) ⟨hξlam.trans hlamγ, not_lt.mp hge⟩)
    have hlamLim : IsSuccLimit lam := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit lam with h0 | ⟨ξ₀, hS⟩ | hL
      · obtain ⟨_, ⟨ξ, hξγ, rfl⟩, _, hξβ⟩ := hLim.2 0 hLim.1
        have h1 : f 0 ≤ f ξ := hMono 0 ξ zero_le hξγ
        exact False.elim ((hβle.trans (h0 ▸ h1)).not_gt hξβ)
      · have hξ₀lam : ξ₀ < lam := hS ▸ Order.lt_succ ξ₀
        have hξ₀β : f ξ₀ < β := hLtlam ξ₀ hξ₀lam
        obtain ⟨_, ⟨ξ, hξγ, rfl⟩, h1, h2⟩ := hLim.2 (f ξ₀) hξ₀β
        have hξ₀ξ : ξ₀ < ξ := by
          by_contra hge
          exact h1.not_ge (hMono ξ ξ₀ (not_lt.mp hge) (hξ₀lam.trans hlamγ))
        have hlamξ : lam ≤ ξ := hS ▸ Order.succ_le_of_lt hξ₀ξ
        exact False.elim ((hβle.trans (hMono lam ξ hlamξ hξγ)).not_gt h2)
      · exact hL
    have hflamEq : f lam = β := by
      refine le_antisymm ?_ hβle
      rw [hCont lam hlamγ hlamLim]
      exact ciSup_le' fun ξ ↦ (hLtlam ξ.val ξ.property).le
    have hInter : S ∩ Set.Iio β = f '' Set.Iio lam := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_image, S]
      constructor
      · rintro ⟨⟨ξ, hξγ, rfl⟩, hlt⟩
        refine ⟨ξ, ?_, rfl⟩
        by_contra hge
        exact hlt.not_ge (hβle.trans (hMono lam ξ (not_lt.mp hge) hξγ))
      · rintro ⟨ξ, hξlam, rfl⟩
        exact ⟨⟨ξ, hξlam.trans hlamγ, rfl⟩, hLtlam ξ hξlam⟩
    exact ⟨lam, hlamγ, hlamLim, hLtlam, hflamEq, hInter⟩
  have hOtp : Ordinal.type (· < · : S → S → Prop) ≤ Ordinal.lift.{u + 1} γ := by
    let g : S → Ordinal.{u} := fun x ↦ sInf {ξ : Ordinal.{u} | ξ < γ ∧ f ξ = x.val}
    have hgSpec : ∀ x : S, g x < γ ∧ f (g x) = x.val := fun x ↦
      csInf_mem (s := {ξ : Ordinal.{u} | ξ < γ ∧ f ξ = x.val}) x.property
    let emb : ((· < · : S → S → Prop) ↪r (· < · : Set.Iio γ → Set.Iio γ → Prop)) :=
      ⟨⟨fun x ↦ ⟨g x, (hgSpec x).1⟩, fun x y h ↦ Subtype.ext (by
          have h1 : g x = g y := congrArg Subtype.val h
          rw [← (hgSpec x).2, ← (hgSpec y).2, h1])⟩,
        fun {x y} ↦ by
          change g x < g y ↔ x.val < y.val
          constructor
          · intro hlt
            by_contra hge
            have hle : y.val ≤ x.val := not_lt.mp hge
            rcases hle.eq_or_lt with hEq | hylt
            · exact hlt.ne (congrArg g (Subtype.ext hEq.symm))
            · exact hylt.not_ge ((hgSpec x).2 ▸ (hgSpec y).2 ▸
                hMono (g x) (g y) hlt.le (hgSpec y).1)
          · intro hlt
            by_contra hge
            exact hlt.not_ge ((hgSpec x).2 ▸ (hgSpec y).2 ▸
              hMono (g y) (g x) (not_lt.mp hge) (hgSpec x).1)⟩
    calc Ordinal.type (· < · : S → S → Prop)
      _ ≤ Ordinal.type (· < · : Set.Iio γ → Set.Iio γ → Prop) := emb.ordinal_type_le
      _ = Ordinal.lift.{u + 1} γ := by rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
  exact ⟨hSub, hUnb, hLimPt, hOtp⟩

/-! ### 3. Branch 2B Canonical Drop Parameter `dropStage` and `dropGenList` -/

/-- Unique drop stage `jStar` with `(reductTower β (jStar + 1)).1 = α < (reductTower β jStar).1`
(defaulting to `0` if none exists). -/
noncomputable def dropStage (β α : Ordinal.{u}) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, (reductTower β (j + 1)).1 = α ∧ α < (reductTower β j).1
    then Nat.find h else 0

theorem dropStage_unique {β α : Ordinal.{u}} (hβ : 0 < β) {j₁ j₂ : ℕ}
    (h1 : (reductTower β (j₁ + 1)).1 = α ∧ α < (reductTower β j₁).1)
    (h2 : (reductTower β (j₂ + 1)).1 = α ∧ α < (reductTower β j₂).1) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hle : (reductTower β j₂).1 ≤ (reductTower β (j₁ + 1)).1 :=
      reductTower_le hβ (Nat.succ_le_of_lt hlt)
    exact False.elim (h2.2.not_ge (h1.1 ▸ hle))
  · rfl
  · have hle : (reductTower β j₁).1 ≤ (reductTower β (j₂ + 1)).1 :=
      reductTower_le hβ (Nat.succ_le_of_lt hgt)
    exact False.elim (h1.2.not_ge (h2.1 ▸ hle))

theorem dropStage_spec {β α : Ordinal.{u}} (hβ : 0 < β) (hαβ : α < β) {n : ℕ}
    (hρn : (reductTower β n).1 = α) :
    dropStage β α < n ∧
    (reductTower β (dropStage β α + 1)).1 = α ∧
    α < (reductTower β (dropStage β α)).1 := by
  classical
  have hExLe : ∃ k : ℕ, (reductTower β k).1 ≤ α := ⟨n, hρn.le⟩
  set m := Nat.find hExLe
  have hmLe : (reductTower β m).1 ≤ α := Nat.find_spec hExLe
  rcases hmEq : m with _ | j
  · rw [hmEq, reductTower_zero] at hmLe
    exact False.elim (hαβ.not_ge hmLe)
  · have hjGt : α < (reductTower β j).1 :=
      lt_of_not_ge (Nat.find_min hExLe (show j < Nat.find hExLe by omega))
    have hj1LeN : j + 1 ≤ n := by
      have h1 : Nat.find hExLe ≤ n := Nat.find_le hρn.le
      omega
    have hGe : α ≤ (reductTower β (j + 1)).1 := hρn ▸ reductTower_le hβ hj1LeN
    have hj1Eq : (reductTower β (j + 1)).1 = α := le_antisymm (hmEq ▸ hmLe) hGe
    have hEx : ∃ j' : ℕ, (reductTower β (j' + 1)).1 = α ∧ α < (reductTower β j').1 :=
      ⟨j, hj1Eq, hjGt⟩
    have hFind : (reductTower β (dropStage β α + 1)).1 = α ∧
        α < (reductTower β (dropStage β α)).1 := by
      simp only [dropStage, hEx, ↓reduceDIte]
      exact Nat.find_spec hEx
    have hEqJ : dropStage β α = j := dropStage_unique hβ hFind ⟨hj1Eq, hjGt⟩
    exact ⟨hEqJ ▸ Nat.lt_of_succ_le hj1LeN, hFind.1, hFind.2⟩

/-- Strictly decreasing list `Q` of ordinals `< α` generating `α.toZFSet` over `reductParam` at
stage `j` of `reductTower β`. -/
def IsDropGen (β α : Ordinal.{u}) (j : ℕ) (Q : List Ordinal.{u}) : Prop :=
  Q.Pairwise (· > ·) ∧ (∀ o ∈ Q, o < α) ∧
    α.toZFSet ∈ StrictHullA (reductTower β j).1 (reductTower β j).2
      (ordListSet Q ∪ ordListSet (reductParam (reductTower β j).1 (reductTower β j).2))

theorem exists_isDropGen {β α : Ordinal.{u}} (hM : IsMultIndec α) (hβ : 0 < β) {j : ℕ}
    (hDrop : (reductTower β (j + 1)).1 = α) (hLt : α < (reductTower β j).1) :
    ∃ Q : List Ordinal.{u}, IsDropGen β α j Q := by
  set ρs := (reductTower β j).1
  set As := (reductTower β j).2
  have hρsPos : 0 < ρs := reductTower_pos hβ j
  have hpSpec := reductParam_spec (reductTower_hasParam hβ j)
  have hRedEq : reductOrd ρs As = α := hDrop
  have hαJ : α.toZFSet ∈ jensen ρs :=
    toZFSet_mem_jensen_iff.mpr (hLt.trans_le (by
      simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le ρs))
  have hIn1 := hpSpec.2.2 α.toZFSet hαJ
  rw [hRedEq] at hIn1
  have hSub : ({z | z ∈ jensen α} ∪ ordListSet (reductParam ρs As)) ⊆
      StrictHullA ρs As (ordSeg α ∪ ordListSet (reductParam ρs As)) := by
    rintro z (hzJ | hzP)
    · have h1 := jensen_subset_strictHullA_ords (A := As) hρsPos hLt.le z hzJ
      rw [hM.omega0_mul_eq] at h1
      exact strictHullA_mono Set.subset_union_left h1
    · obtain ⟨o, ho, rfl⟩ := hzP
      exact subset_strictHullA hρsPos (Or.inr ⟨o, ho, rfl⟩)
        (toZFSet_mem_jensen_iff.mpr (hpSpec.2.1 o ho))
  have hIn2 : α.toZFSet ∈ StrictHullA ρs As (ordSeg α ∪ ordListSet (reductParam ρs As)) :=
    (strictHullA_idem hρsPos).subset (strictHullA_mono hSub hIn1)
  obtain ⟨L, hLlt, hInL⟩ := exists_list_strictHullA_ordSeg_union hIn2
  obtain ⟨Q, hQpw, hQmem⟩ := exists_strictly_decreasing_list L
  refine ⟨Q, hQpw, fun o ho ↦ hLlt o ((hQmem o).mp ho), ?_⟩
  exact strictHullA_mono
    (Set.union_subset_union_left _ (ordListSet_subset_of_subset fun o ho ↦ (hQmem o).mpr ho)) hInL

/-- Lexicographically least strictly decreasing drop-generator list `Q₀` for `(β, α, j)`. -/
noncomputable def dropGenList (β α : Ordinal.{u}) (j : ℕ) : List Ordinal.{u} := by
  classical
  exact if h : ∃ Q, IsDropGen β α j Q then
    (WellFounded.min wf_lex_pairwise_gt {q | IsDropGen β α j q.val}
      (let ⟨Q, hQ⟩ := h; ⟨⟨Q, hQ.1⟩, hQ⟩)).val
  else []

theorem dropGenList_spec {β α : Ordinal.{u}} {j : ℕ} (h : ∃ Q, IsDropGen β α j Q) :
    IsDropGen β α j (dropGenList β α j) := by
  classical
  simp only [dropGenList, h, ↓reduceDIte]
  exact WellFounded.min_mem wf_lex_pairwise_gt {q | IsDropGen β α j q.val}
    (let ⟨Q, hQ⟩ := h; ⟨⟨Q, hQ.1⟩, hQ⟩)

theorem dropGenList_min {β α : Ordinal.{u}} {j : ℕ} (h : ∃ Q, IsDropGen β α j Q)
    {Q : List Ordinal.{u}} (hQ : IsDropGen β α j Q) :
    ¬ List.Lex (· < ·) Q (dropGenList β α j) := by
  classical
  simp only [dropGenList, h, ↓reduceDIte]
  exact fun hlex ↦ WellFounded.not_lt_min wf_lex_pairwise_gt {r | IsDropGen β α j r.val}
    (x := ⟨Q, hQ.1⟩) hQ hlex

/-- Exact reflection of `dropGenList` along the drop-stage embedding `π₀` from
`branch2B_reflection_lt`. -/
theorem dropGenList_eq_of_emb {α₀ α β₀ β : Ordinal.{u}} {j : ℕ} {π₀ : ZFSet.{u} → ZFSet.{u}}
    (hM₀ : IsMultIndec α₀) (hβ₀ : 0 < β₀) (hα₀α : α₀ < α)
    (hα₀LtS : α₀ < (reductTower β₀ j).1)
    (hEmbS : IsSigma1EmbA (reductTower β₀ j).1 (reductTower β₀ j).2
      (reductTower β j).1 (reductTower β j).2 π₀)
    (hMap : mapOrdList π₀ (reductParam (reductTower β₀ j).1 (reductTower β₀ j).2) =
      reductParam (reductTower β j).1 (reductTower β j).2)
    (hIdα₀ : ∀ x ∈ jensen α₀, π₀ x = x) (hπx_α : π₀ α₀.toZFSet = α.toZFSet)
    (hEx : ∃ Q, IsDropGen β α j Q)
    (hQlt : ∀ o ∈ dropGenList β α j, o < α₀) :
    dropGenList β₀ α₀ j = dropGenList β α j := by
  set Q₀ := dropGenList β α j
  set ρ0s := (reductTower β₀ j).1
  set A0s := (reductTower β₀ j).2
  set ρs := (reductTower β j).1
  set As := (reductTower β j).2
  have hρ0sPos : 0 < ρ0s := reductTower_pos hβ₀ j
  have hQ₀Spec : IsDropGen β α j Q₀ := dropGenList_spec hEx
  have hImgParam : π₀ '' ordListSet (reductParam ρ0s A0s) = ordListSet (reductParam ρs As) := by
    rw [← hMap]
    exact (hEmbS.mapOrdList_set hρ0sPos (reductParam_lt ρ0s A0s)).symm
  have hImgIdList : ∀ L : List Ordinal.{u}, (∀ o ∈ L, o < α₀) →
      π₀ '' ordListSet L = ordListSet L := fun L hL ↦ by
    ext z; simp only [Set.mem_image, ordListSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨o, ho, hIdα₀ _ (toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ hL o ho))⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨o.toZFSet, ⟨o, ho, rfl⟩,
        hIdα₀ _ (toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ hL o ho))⟩
  have hSubJ : ∀ L : List Ordinal.{u}, (∀ o ∈ L, o < α₀) →
      ∀ x ∈ ordListSet L ∪ ordListSet (reductParam ρ0s A0s), x ∈ jensen ρ0s := by
    intro L hL x hx
    rcases hx with ⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩
    · exact toZFSet_mem_jensen_iff.mpr ((hL o ho).trans (hα₀LtS.trans_le
        (by simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le ρ0s)))
    · exact toZFSet_mem_jensen_iff.mpr (reductParam_lt ρ0s A0s o ho)
  have hQ₀Good0 : IsDropGen β₀ α₀ j Q₀ := by
    refine ⟨hQ₀Spec.1, hQlt, ?_⟩
    refine strictHullA_reflect hEmbS (hSubJ Q₀ hQlt)
      (toZFSet_mem_jensen_iff.mpr (hα₀LtS.trans_le
        (by simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le ρ0s))) ?_
    rw [Set.image_union, hImgIdList Q₀ hQlt, hImgParam, hπx_α]
    exact hQ₀Spec.2.2
  set Q' := dropGenList β₀ α₀ j
  have hQ'Spec : IsDropGen β₀ α₀ j Q' := dropGenList_spec ⟨Q₀, hQ₀Good0⟩
  rcases list_lex_trichotomy Q' Q₀ with hLex | hEq | hLex'
  · have hQ'Good : IsDropGen β α j Q' := by
      refine ⟨hQ'Spec.1, fun o ho ↦ (hQ'Spec.2.1 o ho).trans hα₀α, ?_⟩
      have hPush := strictHullA_pushforward hEmbS ⟨α₀.toZFSet, hQ'Spec.2.2, rfl⟩
      rw [hπx_α, Set.image_union, hImgIdList Q' hQ'Spec.2.1, hImgParam] at hPush
      exact hPush
    exact (dropGenList_min hEx hQ'Good hLex).elim
  · exact hEq
  · exact (dropGenList_min ⟨Q₀, hQ₀Good0⟩ hQ₀Good0 hLex').elim

/-! ### 4. Branch 2B Club Construction and Complete Eventual Coherence -/

/-- Canonical initial parameter list for Branch 2B at ordinal `α`: `[]` if `singLevel α = α`,
else the minimal drop-generator list `dropGenList (singLevel α) α (dropStage (singLevel α) α)`. -/
noncomputable def branch2BInitList (α : Ordinal.{u}) : List Ordinal.{u} := by
  classical
  exact if singLevel α = α then []
    else dropGenList (singLevel α) α (dropStage (singLevel α) α)

/-- Canonical Branch 2B club `branch2BClub α` (valid whenever `IsMultIndecLim α`,
`∃ β', ¬ IsRegularInJensen α (β' + 1)`, and
`(reductTower (singLevel α) (singReductOf (singLevel α) α)).1 = α`). -/
noncomputable def branch2BClub (α : Ordinal.{u}) : Set Ordinal.{u} := by
  classical
  let β := singLevel α
  let n := singReductOf β α
  let An := (reductTower β n).2
  let p₀ := branch2BInitList α
  let k := peelStop α An p₀
  let γ := peelOrd α An p₀ k
  let p := peelList α An p₀ k
  exact if γ = 0 then
    if h : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
        (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m
      then Set.range (Classical.choose h)
      else ∅
  else
    (fun ξ : Ordinal.{u} ↦ hullSupOrd (StrictHullA α An (ordSeg ξ ∪ ordListSet p))) '' Set.Iio γ

/-- Complete verification of Branch 2B (`ρ_n = α`): club properties, `IsMultIndec` elements,
`otp < α`, and eventual coherence (including preservation of Branch 2B at coherent limit points). -/
theorem branch2BClub_spec {α : Ordinal.{u}} (hML : IsMultIndecLim α)
    (hExReg : ∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α (β' + 1))
    (hρn : (reductTower (singLevel α) (singReductOf (singLevel α) α)).1 = α) :
    branch2BClub α ⊆ Set.Iio α ∧
    (∀ η ∈ branch2BClub α, IsMultIndec η) ∧
    (∀ ξ < α, ∃ η ∈ branch2BClub α, ξ ≤ η) ∧
    (∀ α₀ < α, IsLimitPoint (branch2BClub α) α₀ → α₀ ∈ branch2BClub α) ∧
    Ordinal.type (· < · : branch2BClub α → branch2BClub α → Prop) < Ordinal.lift.{u + 1} α ∧
    ∃ τ < α, ∀ α₀ < α, τ < α₀ → IsLimitPoint (branch2BClub α) α₀ →
      IsMultIndecLim α₀ ∧
      (∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α₀ (β' + 1)) ∧
      (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).1 = α₀ ∧
      branch2BClub α₀ = branch2BClub α ∩ Set.Iio α₀ := by
  classical
  set β := singLevel α
  have hSingLv := singLevel_spec hML.1 hExReg
  have hNotReg : ¬ IsRegularInJensen α (β + 1) := hSingLv.1
  have hReg : IsRegularInJensen α β := hSingLv.2.1
  have hαleβ : α ≤ β := hSingLv.2.2.1
  have hβPos : 0 < β := hSingLv.2.2.2.1
  have hαωβ : α ≤ Ordinal.omega0 * β := hSingLv.2.2.2.2
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hML.1.1
  have hαLim : IsSuccLimit α := hML.1.isSuccLimit
  have hExSing : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α :=
    exists_isSigma1SingA_reductTower hML.1 hβPos hαωβ hNotReg
  set n := singReductOf β α
  set An := (reductTower β n).2
  have hSingN : IsSigma1SingA α An α := by
    have h1 := (singReductOf_spec hExSing).1; rwa [hρn] at h1
  set p₀ := branch2BInitList α
  have hp₀Lt : ∀ o ∈ p₀, o < α := by
    simp only [p₀, branch2BInitList]
    split_ifs with hEq
    · intro _ h; exact (List.not_mem_nil h).elim
    · have hαltβ : α < β := lt_of_le_of_ne hαleβ (Ne.symm hEq)
      obtain ⟨_, hDrop, hLt⟩ := dropStage_spec hβPos hαltβ hρn
      exact (dropGenList_spec (exists_isDropGen hML.1 hβPos hDrop hLt)).2.1
  -- Initial cofinal bound `θ₀ < α`.
  have hExCof0 : ∃ θ < α, IsCofinalInLevel α An (ordSeg θ ∪ ordListSet p₀) := by
    obtain ⟨δ, q, hδα, hq, hCof⟩ := hSingN
    have hqLt : ∀ o ∈ q, o < α := fun o ho ↦ hML.1.omega0_mul_eq ▸ hq o ho
    have hMax : ∃ θ < α, δ ≤ θ ∧ ∀ o ∈ q, o < θ := by
      clear hCof hq
      induction q with
      | nil => exact ⟨δ, hδα, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons a rest ih =>
        obtain ⟨μ, hμα, hδμ, hrest⟩ := ih fun o ho ↦ hqLt o (List.mem_cons_of_mem a ho)
        refine ⟨max μ (a + 1), max_lt hμα
          (Order.succ_eq_add_one a ▸ hαLim.succ_lt (hqLt a (List.mem_cons_self ..))),
          hδμ.trans (le_max_left _ _), fun o ho ↦ ?_⟩
        rcases List.mem_cons.mp ho with rfl | hm
        · exact (Order.succ_eq_add_one o ▸ Order.lt_succ o).trans_le (le_max_right _ _)
        · exact (hrest o hm).trans_le (le_max_left _ _)
    obtain ⟨θ, hθα, hδθ, hqθ⟩ := hMax
    refine ⟨θ, hθα, (isCofinalInLevel_iff_ords hαLim).mpr fun μ hμ ↦ ?_⟩
    rw [hML.1.omega0_mul_eq] at hμ ⊢
    obtain ⟨η, hηα, hμη, hηH⟩ := hCof μ hμ
    refine ⟨η, hηα, hμη, strictHullA_mono (Set.Subset.trans ?_ Set.subset_union_left) hηH⟩
    rintro z (⟨ζ, hζδ, rfl⟩ | ⟨o, hoq, rfl⟩)
    · exact ⟨ζ, hζδ.trans_le hδθ, rfl⟩
    · exact ⟨o, hqθ o hoq, rfl⟩
  have h0 : ∃ θ, IsCofinalInLevel α An (ordSeg θ ∪ ordListSet p₀) :=
    let ⟨θ, _, h⟩ := hExCof0; ⟨θ, h⟩
  have hθ₀Lt : peelOrd α An p₀ 0 < α := by
    obtain ⟨θ, hθα, hCof⟩ := hExCof0
    exact (csInf_le' (s := {θ' | IsCofinalInLevel α An (ordSeg θ' ∪ ordListSet p₀)}) hCof).trans_lt
      hθα
  set k := peelStop α An p₀
  set γ := peelOrd α An p₀ k
  set p := peelList α An p₀ k
  have hγLt : γ < α :=
    (peelOrd_antitone_le_stop h0 (Nat.zero_le k) le_rfl).trans_lt hθ₀Lt
  have hpLt : ∀ o ∈ p, o < α := peelList_lt_bound h0 hp₀Lt hθ₀Lt.le k le_rfl
  rcases peelOrd_peelStop_zero_or_limit h0 with hγ0 | hγLim
  · -- Subcase 2B-0 (`γ = 0`): `StrictHullA α An (ordListSet p)` is countable and cofinal in `α`.
    have hCofP : IsCofinalInLevel α An (ordListSet p) := by
      have h1 : IsCofinalInLevel α An (ordSeg γ ∪ ordListSet p) := peelOrd_mem_cofinal h0 k
      dsimp only [γ] at h1
      rw [hγ0, ordSeg_zero, Set.empty_union] at h1
      exact h1
    have hOrds := (isCofinalInLevel_iff_ords hαLim).mp hCofP
    rw [hML.1.omega0_mul_eq] at hOrds
    obtain ⟨g, hgLt, hgCof⟩ := exists_cofinal_nat_seq_of_cofinal_ordListSet hαPos hOrds
    have hExNat : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
        (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m :=
      exists_strictMono_multIndec_seq_of_cofinal_nat hML hgLt hgCof
    have hClubEq : branch2BClub α = Set.range (Classical.choose hExNat) := by
      have hγ0' : γ = 0 := hγ0
      simp only [branch2BClub]
      change (if γ = 0 then (if h : ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
          (∀ m, f m < α ∧ IsMultIndec (f m)) ∧ ∀ ξ < α, ∃ m, ξ ≤ f m
        then Set.range (Classical.choose h) else ∅) else _) = _
      simp only [hγ0', ↓reduceIte, hExNat, ↓reduceDIte]
    rw [hClubEq]
    obtain ⟨hSM, hMem, hCof⟩ := Classical.choose_spec hExNat
    obtain ⟨h1, h2, h3, hNoLim, h5⟩ := natSeqClub_spec hML.1.1 hSM hMem hCof
    exact ⟨h1, h2, h3, fun α₀ hα₀ hL ↦ (hNoLim α₀ hα₀ hL).elim, h5,
      0, hαPos, fun α₀ hα₀ _ hL ↦ (hNoLim α₀ hα₀ hL).elim⟩
  · -- Subcase 2B-1 (`IsSuccLimit γ`): continuous `hullSupOrd` club `f '' Set.Iio γ`.
    have hγNe0 : γ ≠ 0 := hγLim.bot_lt.ne'
    let f : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
      hullSupOrd (StrictHullA α An (ordSeg ξ ∪ ordListSet p))
    have hClubEq : branch2BClub α = f '' Set.Iio γ := by
      simp only [branch2BClub]
      change (if γ = 0 then _ else f '' Set.Iio γ) = f '' Set.Iio γ
      simp only [hγNe0, ↓reduceIte]
    have hfLt : ∀ ξ < γ, f ξ < α := fun ξ hξγ ↦ by
      have hNot : ¬ IsCofinalInLevel α An (ordSeg ξ ∪ ordListSet p) := fun hC ↦
        hξγ.not_ge (csInf_le' (s := {θ | IsCofinalInLevel α An (ordSeg θ ∪ ordListSet p)}) hC)
      exact lt_of_le_of_ne (hullSupOrd_le fun _ hy ↦ hy.1) hNot
    have hfMono : ∀ ξ₁ ξ₂, ξ₁ ≤ ξ₂ → ξ₂ < γ → f ξ₁ ≤ f ξ₂ := fun ξ₁ ξ₂ hle _ ↦
      hullSupOrd_mono (strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono hle)))
        ⟨α, fun _ hy ↦ hy.1⟩
    have hfCont : ∀ lam ≤ γ, IsSuccLimit lam → f lam = ⨆ ξ : Set.Iio lam, f ξ.val :=
      fun lam _ hlamLim ↦ by
        let hNE : Nonempty (Set.Iio lam) := ⟨⟨0, hlamLim.bot_lt⟩⟩
        simp only [f]
        rw [strictHullA_ordSeg_union_eq_iUnion hlamLim]
        exact @hullSupOrd_iUnion (Set.Iio lam) hNE _ ⟨α, fun _ _ hy ↦ hy.1⟩
    have hfSup : (⨆ ξ : Set.Iio γ, f ξ.val) = α := by
      rw [← hfCont γ le_rfl hγLim]
      exact peelOrd_mem_cofinal h0 k
    obtain ⟨hSub, hUnb, hLimPt, hOtpLe⟩ :=
      mono_cont_image_club hfLt hfMono (fun lam hlamγ hlamLim ↦ hfCont lam hlamγ.le hlamLim) hfSup
    have hInd : ∀ η ∈ f '' Set.Iio γ, IsMultIndec η := by
      rintro _ ⟨ξ, hξγ, rfl⟩
      exact isMultIndec_hullSupOrd hML.1 (strictHullA_tarskiVaught hαPos) (hfLt ξ hξγ)
    -- Construct coherence threshold `τ < α`.
    have hListMax : ∀ L : List Ordinal.{u}, (∀ o ∈ L, o < α) → ∃ μ < α, ∀ o ∈ L, o < μ := by
      intro L
      induction L with
      | nil => exact fun _ ↦ ⟨0, hαPos, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons a rest ih =>
        intro hL
        obtain ⟨μ, hμα, hrest⟩ := ih fun o ho ↦ hL o (List.mem_cons_of_mem a ho)
        refine ⟨max μ (a + 1), max_lt hμα
          (Order.succ_eq_add_one a ▸ hαLim.succ_lt (hL a (List.mem_cons_self ..))), fun o ho ↦ ?_⟩
        rcases List.mem_cons.mp ho with rfl | hm
        · exact (Order.succ_eq_add_one o ▸ Order.lt_succ o).trans_le (le_max_right _ _)
        · exact (hrest o hm).trans_le (le_max_left _ _)
    obtain ⟨μp, hμpα, hμpBnd⟩ := hListMax p hpLt
    have hPeelBnd : ∀ m ≤ k, ∃ σ < α, ∀ i < m, ∀ γi : Ordinal.{u},
        peelOrd α An p₀ i = γi + 1 →
          hullSupOrd (StrictHullA α An (ordSeg γi ∪ ordListSet (peelList α An p₀ i))) < σ := by
      intro m
      induction m with
      | zero => exact fun _ ↦ ⟨0, hαPos, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
      | succ m ih =>
        intro hm
        obtain ⟨σ₁, hσ₁α, hPrev⟩ := ih (Nat.le_of_succ_le hm)
        have hmLt : m < k := Nat.lt_of_succ_le hm
        have hNotDone := (peelStop_spec h0).2 m hmLt
        simp only [IsPeelDone, not_not] at hNotDone
        obtain ⟨γm, hγm⟩ := hNotDone
        have hNotCof : ¬ IsCofinalInLevel α An (ordSeg γm ∪ ordListSet (peelList α An p₀ m)) := by
          intro hC
          have h1 : peelOrd α An p₀ m ≤ γm := csInf_le' hC
          rw [hγm] at h1
          exact (Order.succ_eq_add_one γm ▸ Order.lt_succ γm).not_ge h1
        have hSupLt : hullSupOrd (StrictHullA α An (ordSeg γm ∪ ordListSet (peelList α An p₀ m))) <
            α := lt_of_le_of_ne (hullSupOrd_le fun _ hy ↦ hy.1) hNotCof
        let b := hullSupOrd (StrictHullA α An (ordSeg γm ∪ ordListSet (peelList α An p₀ m))) + 1
        have hbα : b < α := by
          change hullSupOrd _ + 1 < α
          rw [← Order.succ_eq_add_one]; exact hαLim.succ_lt hSupLt
        refine ⟨max σ₁ b, max_lt hσ₁α hbα, fun i hi γi hγi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (hPrev i hlt γi hγi).trans_le (le_max_left _ _)
        · have hEq : γi = γm := by
            have h1 : γi + 1 = γm + 1 := hγi.symm.trans hγm
            simpa [Order.succ_eq_add_one] using h1
          subst hEq
          have hltb : hullSupOrd (StrictHullA α An (ordSeg γi ∪ ordListSet (peelList α An p₀ i))) <
              b := by
            change hullSupOrd _ < hullSupOrd _ + 1
            rw [← Order.succ_eq_add_one]; exact Order.lt_succ _
          exact hltb.trans_le (le_max_right _ _)
    obtain ⟨σ, hσα, hσBnd⟩ := hPeelBnd k le_rfl
    let τ : Ordinal.{u} := max (max γ μp) σ
    have hτα : τ < α := max_lt (max_lt hγLt hμpα) hσα
    rw [hClubEq]
    refine ⟨hSub, hInd, hUnb, fun α₀ hα₀ hL ↦ ?_,
      hOtpLe.trans_lt (Ordinal.lift_lt.mpr hγLt), τ, hτα, ?_⟩
    · obtain ⟨lam, hlamγ, _, _, hflam, _⟩ := hLimPt α₀ hα₀ hL
      exact ⟨lam, hlamγ, hflam⟩
    · intro α₀ hα₀ hτα₀ hLim
      have hα₀ML : IsMultIndecLim α₀ := isMultIndecLim_of_isLimitPoint hInd hLim
      have hα₀Pos : 0 < α₀ := Ordinal.omega0_pos.trans hα₀ML.1.1
      obtain ⟨lam, hlamγ, hlamLim, hfLtα₀, hflamEq, hInter⟩ := hLimPt α₀ hα₀ hLim
      set H := StrictHullA α An (ordSeg lam ∪ ordListSet p)
      set A₀ : Set ZFSet.{u} := An ∩ {z : ZFSet.{u} | z ∈ jensen α₀}
      have hA₀agree : ∀ x ∈ jensen α₀, x ∈ A₀ ↔ x ∈ An :=
        fun _ hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
      have hHsub : IsSigma1SubA α An H := strictHullA_tarskiVaught hαPos
      have hHsup : hullSupOrd H = α₀ := hflamEq
      have hHlt : hullSupOrd H < α := hHsup.symm ▸ hα₀
      have hHJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H := fun w hw ↦
        strictHullA_mono (Set.empty_subset _) (jensen_one_subset_strictHullA_empty hαPos w hw)
      have hHsubα₀ : ∀ x ∈ H, x ∈ jensen α₀ :=
        hHsup ▸ subset_jensen_hullSupOrd ⟨α, fun _ hy ↦ hy.1⟩
      have hH0eq : StrictHullA α₀ A₀ (ordSeg lam ∪ ordListSet p) = H :=
        strictHullA_eq_inter_of_subset_jensen hαPos hα₀.le hA₀agree hHsubα₀
      have hγltα₀ : γ < α₀ := ((le_max_left γ μp).trans (le_max_left _ σ)).trans_lt hτα₀
      have hlamltα₀ : lam < α₀ := hlamγ.trans hγltα₀
      have hpLtα₀ : ∀ o ∈ p, o < α₀ := fun o ho ↦
        (hμpBnd o ho).trans (((le_max_right γ μp).trans (le_max_left _ σ)).trans_lt hτα₀)
      have hσltα₀ : σ < α₀ := (le_max_right _ σ).trans_lt hτα₀
      have hSing0 : IsSigma1SingA α₀ A₀ α₀ := by
        refine ⟨lam, p, hlamltα₀, fun o ho ↦ hα₀ML.1.omega0_mul_eq.symm ▸ hpLtα₀ o ho, ?_⟩
        have hOrds := (isCofinalInLevel_iff_ords hα₀ML.1.isSuccLimit).mp (show
          IsCofinalInLevel α₀ A₀ (ordSeg lam ∪ ordListSet p) by
            simp only [IsCofinalInLevel, hH0eq, hHsup])
        rwa [hα₀ML.1.omega0_mul_eq] at hOrds
      -- Apply Branch 2B tower reflection (`β = α` vs `α < β`) and reflect `p₀`.
      have hRefl : (∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α₀ (β' + 1)) ∧
          (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).1 = α₀ ∧
          (reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀)).2 = A₀ ∧
          branch2BInitList α₀ = p₀ := by
        by_cases hβα : β = α
        · have hEx' : ∃ j : ℕ, IsSigma1SingA (reductTower α j).1 (reductTower α j).2 α := by
            have h := hExSing; rw [hβα] at h; exact h
          have hρn' : (reductTower α (singReductOf α α)).1 = α := by
            have h := hρn; dsimp only [n] at h; rw [hβα] at h; exact h
          have hH' : IsSigma1SubA α (reductTower α (singReductOf α α)).2 H := by
            simpa [An, n, hβα] using hHsub
          have hSing0' : IsSigma1SingA (hullSupOrd H)
              ((reductTower α (singReductOf α α)).2 ∩ {z | z ∈ jensen (hullSupOrd H)})
              (hullSupOrd H) := by
            simpa [A₀, An, n, hβα, hHsup] using hSing0
          obtain ⟨_, hExR0, hSL0, hSR0, hTow0⟩ :=
            branch2B_reflection_eq hML.1 hEx' hρn' hH' hHJ1 hHlt hSing0'
          rw [hHsup] at hExR0 hSL0 hSR0 hTow0
          have hTow0' : reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀) = (α₀, A₀) := by
            rw [hSL0, hSR0]
            simpa [An, n, hβα, A₀] using hTow0
          refine ⟨hExR0, congrArg Prod.fst hTow0', congrArg Prod.snd hTow0', ?_⟩
          have hβα' : singLevel α = α := hβα
          simp only [branch2BInitList, p₀, hSL0, hβα', ↓reduceIte]
        · have hαltβ : α < β := lt_of_le_of_ne hαleβ (Ne.symm hβα)
          set jStar := dropStage β α
          obtain ⟨hjStar, hDrop, hLtS⟩ := dropStage_spec hβPos hαltβ hρn
          have hExQ : ∃ Q, IsDropGen β α jStar Q := exists_isDropGen hML.1 hβPos hDrop hLtS
          set Q₀ := dropGenList β α jStar
          have hp₀EqQ : p₀ = Q₀ := by
            have hβα' : singLevel α ≠ α := hβα
            simp only [p₀, branch2BInitList, hβα', ↓reduceIte, Q₀, jStar]
            rfl
          have hQ₀SubP : ∀ o ∈ Q₀, o ∈ p := fun o ho ↦
            peelList_subset_of_le_stop h0 (Nat.zero_le k) le_rfl o (hp₀EqQ.symm ▸ ho)
          have hQ₀Ltα₀ : ∀ o ∈ Q₀, o < α₀ := fun o ho ↦ hpLtα₀ o (hQ₀SubP o ho)
          have hQ₀H : ordListToTuple Q₀ ∈ H :=
            ordListToTuple_mem_of_isSigma1SubA hαPos hHsub hHJ1 fun o ho ↦
              subset_strictHullA hαPos (Or.inr ⟨o, hQ₀SubP o ho, rfl⟩)
                (toZFSet_mem_jensen_iff.mpr (hML.1.omega0_mul_eq.symm ▸ hpLt o (hQ₀SubP o ho)))
          have hQ₀Spec := dropGenList_spec hExQ
          obtain ⟨β₀, π₀, _, hβ₀pos, hα₀ltβ₀, hExR0, hSL0, hSR0, hTow0, hAbove, hα₀LtS,
              hEmbS, hMapS, hIdα₀, hπx_α⟩ :=
            branch2B_reflection_lt hML.1 hβPos hReg hExSing hjStar hDrop hLtS hρn
              hQ₀Spec.2.2 hHsub hHJ1 hQ₀H (hHsup.symm ▸ hQ₀Ltα₀) hHlt (hHsup.symm ▸ hSing0)
          rw [hHsup] at hα₀ltβ₀ hExR0 hSL0 hSR0 hTow0 hAbove hα₀LtS hIdα₀ hπx_α
          have hDrop0 : (reductTower β₀ (jStar + 1)).1 = α₀ :=
            hAbove (jStar + 1) (Nat.lt_succ_self jStar) (Nat.succ_le_of_lt hjStar)
          have hjStar0 : dropStage β₀ α₀ = jStar := by
            have h1 := dropStage_spec hβ₀pos hα₀ltβ₀ (congrArg Prod.fst hTow0)
            exact dropStage_unique hβ₀pos ⟨h1.2.1, h1.2.2⟩ ⟨hDrop0, hα₀LtS⟩
          have hQ₀Eq0 : dropGenList β₀ α₀ jStar = Q₀ :=
            dropGenList_eq_of_emb hα₀ML.1 hβ₀pos hα₀ hα₀LtS hEmbS hMapS hIdα₀ hπx_α hExQ hQ₀Ltα₀
          have hTow0' : reductTower (singLevel α₀) (singReductOf (singLevel α₀) α₀) = (α₀, A₀) := by
            rw [hSL0, hSR0]; exact hTow0
          refine ⟨hExR0, congrArg Prod.fst hTow0', congrArg Prod.snd hTow0', ?_⟩
          simp only [branch2BInitList, hSL0, hα₀ltβ₀.ne', ↓reduceIte, hjStar0, hQ₀Eq0, hp₀EqQ]
      obtain ⟨hExR0, hρn0, hAn0, hp₀0⟩ := hRefl
      -- Peeling coherence by `Nat` induction on `i ≤ k`.
      have hPeelInd : ∀ i ≤ k,
          peelList α₀ A₀ p₀ i = peelList α An p₀ i ∧
          ∀ j < i, peelOrd α₀ A₀ p₀ j = peelOrd α An p₀ j := by
        intro i
        induction i with
        | zero => intro _; exact ⟨rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
        | succ i ih =>
          intro hi1
          have hiLt : i < k := Nat.lt_of_succ_le hi1
          obtain ⟨hLi, hPrev⟩ := ih hiLt.le
          have hNotDone := (peelStop_spec h0).2 i hiLt
          simp only [IsPeelDone, not_not] at hNotDone
          obtain ⟨γi, hγi⟩ := hNotDone
          have hCofUpper : IsCofinalInLevel α₀ A₀
              (ordSeg (γi + 1) ∪ ordListSet (peelList α₀ A₀ p₀ i)) := by
            rw [hLi, ← hγi]
            have hSubG : ordSeg lam ∪ ordListSet p ⊆
                ordSeg (peelOrd α An p₀ i) ∪ ordListSet (peelList α An p₀ i) :=
              (Set.union_subset_union_left _ (ordSeg_mono hlamγ.le)).trans
                (peel_gens_subset_of_le_stop h0 hiLt.le le_rfl)
            exact isCofinalInLevel_mono hSubG (show IsCofinalInLevel α₀ A₀
              (ordSeg lam ∪ ordListSet p) by simp only [IsCofinalInLevel, hH0eq, hHsup])
          have hLeUpper : peelOrd α₀ A₀ p₀ i ≤ γi + 1 := csInf_le' hCofUpper
          have hGtLower : γi < peelOrd α₀ A₀ p₀ i := by
            by_contra hle
            have hCofLow : IsCofinalInLevel α₀ A₀
                (ordSeg γi ∪ ordListSet (peelList α An p₀ i)) := by
              rw [← hLi]
              have hMem : IsCofinalInLevel α₀ A₀
                  (ordSeg (peelOrd α₀ A₀ p₀ i) ∪ ordListSet (peelList α₀ A₀ p₀ i)) :=
                csInf_mem (s := {θ | IsCofinalInLevel α₀ A₀
                  (ordSeg θ ∪ ordListSet (peelList α₀ A₀ p₀ i))}) ⟨γi + 1, hCofUpper⟩
              exact isCofinalInLevel_mono
                (Set.union_subset_union_left _ (ordSeg_mono (not_lt.mp hle))) hMem
            have hSubLvl : StrictHullA α₀ A₀ (ordSeg γi ∪ ordListSet (peelList α An p₀ i)) ⊆
                StrictHullA α An (ordSeg γi ∪ ordListSet (peelList α An p₀ i)) :=
              strictHullA_mono_level hα₀.le hA₀agree
            have hSupLe : α₀ ≤ hullSupOrd
                (StrictHullA α An (ordSeg γi ∪ ordListSet (peelList α An p₀ i))) :=
              hCofLow ▸ hullSupOrd_mono hSubLvl ⟨α, fun _ hy ↦ hy.1⟩
            exact hSupLe.not_gt ((hσBnd i hiLt γi hγi).trans hσltα₀)
          have hOrdEq : peelOrd α₀ A₀ p₀ i = γi + 1 :=
            le_antisymm hLeUpper (Order.succ_le_of_lt hGtLower)
          have h0' : ∃ θ, IsCofinalInLevel α₀ A₀ (ordSeg θ ∪ ordListSet p₀) := by
            have hSubG0 : ordSeg lam ∪ ordListSet p ⊆ ordSeg (peelOrd α An p₀ 0) ∪ ordListSet p₀ :=
              (Set.union_subset_union_left _ (ordSeg_mono hlamγ.le)).trans
                (peel_gens_subset_of_le_stop h0 (Nat.zero_le k) le_rfl)
            exact ⟨peelOrd α An p₀ 0, isCofinalInLevel_mono hSubG0
              (show IsCofinalInLevel α₀ A₀ (ordSeg lam ∪ ordListSet p) by
                simp only [IsCofinalInLevel, hH0eq, hHsup])⟩
          have hListSucc : peelList α₀ A₀ p₀ (i + 1) = peelList α An p₀ (i + 1) := by
            rw [(peelOrd_succ_le_pred h0' hOrdEq).1, (peelOrd_succ_le_pred h0 hγi).1, hLi]
          refine ⟨hListSucc, fun j hj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hPrev j hlt
          · exact hOrdEq.trans hγi.symm
      obtain ⟨hListK, hPrevOrd⟩ := hPeelInd k le_rfl
      have hPeelOrdK : peelOrd α₀ A₀ p₀ k = lam := by
        simp only [peelOrd, hListK, minCofinalOrd]
        refine le_antisymm ?_ ?_
        · exact csInf_le' (show IsCofinalInLevel α₀ A₀ (ordSeg lam ∪ ordListSet p) by
            simp only [IsCofinalInLevel, hH0eq, hHsup])
        · refine le_csInf ⟨lam, show IsCofinalInLevel α₀ A₀ (ordSeg lam ∪ ordListSet p) by
            simp only [IsCofinalInLevel, hH0eq, hHsup]⟩ fun ξ hξCof ↦ ?_
          by_contra hlt
          have hξlam : ξ < lam := lt_of_not_ge hlt
          have hHξEq : StrictHullA α₀ A₀ (ordSeg ξ ∪ ordListSet p) =
              StrictHullA α An (ordSeg ξ ∪ ordListSet p) :=
            strictHullA_eq_inter_of_subset_jensen hαPos hα₀.le hA₀agree fun x hx ↦
              jensen_subset_of_le (hfLtα₀ ξ hξlam).le
                (subset_jensen_hullSupOrd ⟨α, fun _ hy ↦ strictHullA_subset_jensen hy⟩ x hx)
          have hEq : f ξ = α₀ := by
            change hullSupOrd (StrictHullA α An (ordSeg ξ ∪ ordListSet p)) = α₀
            rw [← hHξEq]
            exact hξCof
          exact (hfLtα₀ ξ hξlam).ne hEq
      have h0' : ∃ θ, IsCofinalInLevel α₀ A₀ (ordSeg θ ∪ ordListSet p₀) := by
        have hSubG0 : ordSeg lam ∪ ordListSet p ⊆ ordSeg (peelOrd α An p₀ 0) ∪ ordListSet p₀ :=
          (Set.union_subset_union_left _ (ordSeg_mono hlamγ.le)).trans
            (peel_gens_subset_of_le_stop h0 (Nat.zero_le k) le_rfl)
        exact ⟨peelOrd α An p₀ 0, isCofinalInLevel_mono hSubG0
          (show IsCofinalInLevel α₀ A₀ (ordSeg lam ∪ ordListSet p) by
            simp only [IsCofinalInLevel, hH0eq, hHsup])⟩
      have hDoneK : IsPeelDone α₀ A₀ p₀ k := fun ⟨δ, hδ⟩ ↦ by
        rw [hPeelOrdK, ← Order.succ_eq_add_one] at hδ
        exact (hlamLim.succ_lt (hδ ▸ Order.lt_succ δ)).ne hδ.symm
      have hStopK : peelStop α₀ A₀ p₀ = k := by
        refine le_antisymm ?_ ?_
        · by_contra hgt
          exact (peelStop_spec h0').2 k (lt_of_not_ge hgt) hDoneK
        · by_contra hlt
          have hlt' : peelStop α₀ A₀ p₀ < k := lt_of_not_ge hlt
          have hDoneS := (peelStop_spec h0').1
          have hNotDoneS := (peelStop_spec h0).2 _ hlt'
          simp only [IsPeelDone, hPrevOrd _ hlt'] at hDoneS
          exact hNotDoneS hDoneS
      refine ⟨hα₀ML, hExR0, hρn0, ?_⟩
      have hlamNe0 : lam ≠ 0 := hlamLim.bot_lt.ne'
      have hClub0Eq : branch2BClub α₀ =
          (fun ξ : Ordinal.{u} ↦ hullSupOrd (StrictHullA α₀ A₀ (ordSeg ξ ∪ ordListSet p))) ''
            Set.Iio lam := by
        simp only [branch2BClub, hAn0, hp₀0, hStopK, hPeelOrdK, hListK, hlamNe0, ↓reduceIte]
        rfl
      rw [hClub0Eq, hInter]
      ext y; simp only [Set.mem_image, Set.mem_Iio]
      refine exists_congr fun ξ ↦ and_congr_right fun hξlam ↦ ?_
      have hHξEq : StrictHullA α₀ A₀ (ordSeg ξ ∪ ordListSet p) =
          StrictHullA α An (ordSeg ξ ∪ ordListSet p) :=
        strictHullA_eq_inter_of_subset_jensen hαPos hα₀.le hA₀agree fun x hx ↦
          jensen_subset_of_le (hfLtα₀ ξ hξlam).le
            (subset_jensen_hullSupOrd ⟨α, fun _ hy ↦ strictHullA_subset_jensen hy⟩ x hx)
      rw [hHξEq]

end ZFSet
