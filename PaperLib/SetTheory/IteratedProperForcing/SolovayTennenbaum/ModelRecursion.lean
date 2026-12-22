module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelDefinability

/-!
# Transfinite Recursion, Rank, Collection, and Check Names in Transitive ZF Models

Internal recursion principles (under standard Lean axioms) inside arbitrary transitive
$\mathrm{ZF}$-model classes `M : ZFClass.{u}` (without assuming `M` contains all ambient ordinals):

1. **Transitive closure and rank**: `IsZFModel.stTransitiveClsre_mem`, `IsZFModel.stRk_toZFSet_mem`,
   and first-order definability of the von Neumann rank function (`isDef_isRank`).
2. **Ordinal transfinite recursion (`IsZFModel.transfiniteRecursion`)**: general definable
   transfinite recursion along any ordinal `θ` with `θ.toZFSet ∈ M`.
3. **Rank slices and Scott-trick Collection**: `IsZFModel.stRnkSlic_mem` and `IsZFModel.collection`.
4. **Canonical check names**: `IsZFModel.stChckNam_mem` and `isDef_isCheckName`.

## Main declarations

- `ZFClass.IsZFModel.stTransitiveClsre_mem`, `ZFClass.IsZFModel.stRk_toZFSet_mem`,
  `ZFClass.isDef_isRank`.
- `ZFClass.IsRecSeq`, `ZFClass.IsZFModel.transfiniteRecursion`.
- `ZFClass.IsZFModel.stRnkSlic_mem`, `ZFClass.IsZFModel.collection`.
- `ZFClass.IsZFModel.stChckNam_mem`, `ZFClass.isDef_isCheckName`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

section ZFModelRecursion

variable {M : ZFClass.{u}}

/-- Every element `x ∈ M` of a transitive `ZF`-model class `M` has `x.transitiveClosure ∈ M`. -/
theorem IsZFModel.stTransitiveClsre_mem (hZF : M.IsZFModel) {x : ZFSet.{u}} (hx : x ∈ M) :
    x.transitiveClosure ∈ M := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let isIterSeq : M → M → Prop := fun a f ↦
    ∃ d : M, d.val = insert a.val a.val ∧ ZFSet.IsPartialFunc f.val ∧
      f.val.dom = d.val ∧ ZFSet.pair ∅ x ∈ f.val ∧
      ∀ k : M, k.val ∈ a.val → ∀ ks v w : M, ks.val = insert k.val k.val →
        ZFSet.pair k.val v.val ∈ f.val → ZFSet.pair ks.val w.val ∈ f.val → w.val = v.val.sUnion
  have hdefSeq : M.StDef 2 (fun xs ↦ isIterSeq (xs 0) (xs 1)) :=
    StDef.congr (fun xs ↦ by
      simp only [isIterSeq, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine exists_congr fun d ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr eq_comm (and_congr ?_ Iff.rfl)
      exact ⟨fun h ↦ ⟨⟨∅, hrud.empty_mem⟩, rfl, ⟨x, hx⟩, rfl, h⟩,
        fun ⟨a, ha, b, hb, h⟩ ↦ by rw [ha, hb] at h; exact h⟩) <|
    StDef.ex (((isDef_isInsert htr).relabel ![1, 1, 0]).and <|
      ((isDef_isPartialFunc htr).relabel ![2]).and <|
      ((isDef_isDom htr).relabel ![2, 0]).and <|
      (StDef.ex ((StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).and
        (StDef.ex ((StDef.of_const_eq 0 ⟨x, hx⟩).and
          ((isDef_pairMem htr).relabel ![1, 0, 4]))))).and <|
      StDef.all ((StDef.of_mem 0 2).imp (StDef.all (StDef.all (StDef.all
        (((isDef_isInsert htr).relabel ![3, 3, 2]).imp
          (((isDef_pairMem htr).relabel ![3, 1, 6]).imp
            (((isDef_pairMem htr).relabel ![2, 0, 6]).imp
              ((isDef_isSUnion htr).relabel ![1, 0])))))))))
  have hsound : ∀ (n : ℕ) (f : M),
      isIterSeq ⟨(n : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem n⟩ f →
      ∀ k ≤ n, ZFSet.pair (k : Ordinal.{u}).toZFSet (ZFSet.iteratedSUnion k x) ∈ f.val := by
    intro n f ⟨d, hd, hfP, hdom, h0, hstep⟩ k
    induction k with
    | zero => intro _; simpa [ZFSet.iteratedSUnion_zero] using h0
    | succ m ih =>
      intro hm
      have hmlt : m < n := Nat.lt_of_succ_le hm
      have hm_mem : (m : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hmlt)
      have hms_eq : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet =
          insert (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet := by
        rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
      have hms_dom : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ f.val.dom := by
        rw [hdom, hd]
        have hns : insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet =
            ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by
          rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
        rw [hns]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_of_le hm))
      obtain ⟨w, hw⟩ := ZFSet.mem_dom_iff.mp hms_dom
      have hv := ih (Nat.le_of_lt hmlt)
      have hw_eq : w = (ZFSet.iteratedSUnion m x).sUnion :=
        hstep ⟨_, hrud.natCast_toZFSet_mem m⟩ hm_mem ⟨_, hrud.natCast_toZFSet_mem (m + 1)⟩
          ⟨_, pair_right_mem htr (htr.mem_of_mem f.property hv)⟩
          ⟨w, pair_right_mem htr (htr.mem_of_mem f.property hw)⟩ hms_eq hv hw
      rw [ZFSet.iteratedSUnion_succ, ← hw_eq]; exact hw
  have hex : ∀ n : ℕ, ∃ f : M,
      isIterSeq ⟨(n : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem n⟩ f := by
    intro n; induction n with
    | zero =>
      refine ⟨⟨{ZFSet.pair ∅ x}, hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hx)⟩,
        ⟨insert ∅ ∅, hrud.insert_mem hrud.empty_mem hrud.empty_mem⟩, by simp,
        ⟨fun p hp ↦ ⟨∅, x, ZFSet.mem_singleton.mp hp⟩, fun a b₁ b₂ h1 h2 ↦
          (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).2.trans
            (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).2.symm⟩, ?_,
        ZFSet.mem_singleton.mpr rfl, fun k hk ↦ by simp at hk⟩
      ext a
      simp only [ZFSet.mem_dom_iff, ZFSet.mem_singleton, ZFSet.mem_insert_iff,
        ZFSet.notMem_empty, or_false]
      exact ⟨fun ⟨_, h⟩ ↦ (ZFSet.pair_injective h).1, fun h ↦ ⟨x, by rw [h]⟩⟩
    | succ m ih =>
      obtain ⟨f, ⟨d, hd, hfP, hdom, h0, hstep⟩⟩ := ih
      have hvm := hsound m f ⟨d, hd, hfP, hdom, h0, hstep⟩ m le_rfl
      have hvmM : ZFSet.iteratedSUnion m x ∈ M := pair_right_mem htr (htr.mem_of_mem f.property hvm)
      have hms_eq : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet =
          insert (m : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet := by
        rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
      have hnotDom : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ∉ f.val.dom := by
        rw [hdom, hd, ← hms_eq]; exact ZFSet.mem_irrefl _
      let f' : ZFSet.{u} := insert (ZFSet.pair ((m + 1 : ℕ) : Ordinal.{u}).toZFSet
        (ZFSet.iteratedSUnion m x).sUnion) f.val
      have hf'M : f' ∈ M := hrud.insert_mem
        (hrud.pair_mem (hrud.natCast_toZFSet_mem (m + 1)) (hrud.sUnion_mem hvmM)) f.property
      refine ⟨⟨f', hf'M⟩, ⟨insert ((m + 1 : ℕ) : Ordinal.{u}).toZFSet
          ((m + 1 : ℕ) : Ordinal.{u}).toZFSet,
          hrud.insert_mem (hrud.natCast_toZFSet_mem (m + 1)) (hrud.natCast_toZFSet_mem (m + 1))⟩,
        rfl, hfP.insert_mem_iff hnotDom, ?_, ZFSet.mem_insert_of_mem _ h0,
        fun k hk ks v w hks hv hw ↦ ?_⟩
      · ext a; simp only [f', ZFSet.mem_dom_iff, ZFSet.mem_insert_iff]
        refine ⟨fun ⟨b, h⟩ ↦ h.elim (fun hEq ↦ .inl (ZFSet.pair_injective hEq).1)
            (fun hpf ↦ .inr (by rw [hms_eq, ← hd, ← hdom]; exact ZFSet.mem_dom_iff.mpr ⟨b, hpf⟩)),
          fun h ↦ h.elim (fun hEq ↦ ⟨_, .inl (by rw [hEq])⟩) fun ha ↦ by
            rw [hms_eq, ← hd, ← hdom] at ha
            obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp ha; exact ⟨b, .inr hb⟩⟩
      · have hk_lt : k.val = (m : Ordinal.{u}).toZFSet ∨ k.val ∈ (m : Ordinal.{u}).toZFSet := by
          change k.val ∈ ((m + 1 : ℕ) : Ordinal.{u}).toZFSet at hk
          rw [hms_eq, ZFSet.mem_insert_iff] at hk; exact hk
        rcases hk_lt with hkm | hkm
        · have hv_f : ZFSet.pair k.val v.val ∈ f.val := by
            rcases ZFSet.mem_insert_iff.mp hv with hEq | hpf
            · exfalso; have h1 := (ZFSet.pair_injective hEq).1
              rw [hkm] at h1
              exact (Nat.lt_succ_self m).ne (Nat.cast_injective (Ordinal.toZFSet_injective h1))
            · exact hpf
          have hvm' : ZFSet.pair k.val (ZFSet.iteratedSUnion m x) ∈ f.val := by rw [hkm]; exact hvm
          have hv_eq : v.val = ZFSet.iteratedSUnion m x := hfP.2 _ _ _ hv_f hvm'
          have hks_eq : ks.val = ((m + 1 : ℕ) : Ordinal.{u}).toZFSet := by rw [hks, hkm, ← hms_eq]
          rcases ZFSet.mem_insert_iff.mp hw with hEq | hpf
          · exact (ZFSet.pair_injective hEq).2.trans (hv_eq ▸ rfl)
          · exact (hnotDom (ZFSet.mem_dom_iff.mpr ⟨w.val, hks_eq ▸ hpf⟩)).elim
        · have hv_f : ZFSet.pair k.val v.val ∈ f.val :=
            (ZFSet.mem_insert_iff.mp hv).resolve_left fun hEq ↦ by
              apply hnotDom
              rw [hdom, hd, ← (ZFSet.pair_injective hEq).1]
              exact ZFSet.mem_insert_of_mem _ hkm
          have hks_mem : ks.val ∈ d.val := by
            obtain ⟨j, hj, hjEq⟩ := Ordinal.mem_toZFSet_iff.mp hkm
            obtain ⟨r, rfl⟩ := Ordinal.lt_omega0.mp (hj.trans (Ordinal.natCast_lt_omega0 m))
            have hrm : r < m := Nat.cast_lt.mp hj
            rw [hd, ← hms_eq, hks, ← hjEq, ← Ordinal.toZFSet_add_one]
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (by
              rw [show (r : Ordinal.{u}) + 1 = ((r + 1 : ℕ) : Ordinal.{u}) by push_cast; rfl]
              exact Nat.cast_lt.mpr (Nat.succ_lt_succ hrm))
          have hw_f : ZFSet.pair ks.val w.val ∈ f.val :=
            (ZFSet.mem_insert_iff.mp hw).resolve_left fun hEq ↦
              hnotDom (hdom ▸ (ZFSet.pair_injective hEq).1 ▸ hks_mem)
          exact hstep k hkm ks v w hks hv_f hw_f
  have hdefVal : M.StDef 2 (fun xs ↦ ∃ f : M, isIterSeq (xs 0) f ∧
      ZFSet.pair (xs 0).val (xs 1).val ∈ f.val) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    StDef.ex ((hdefSeq.relabel ![1, 0]).and ((isDef_pairMem htr).relabel ![1, 2, 0]))
  have huniq : ∀ a : M, a.val ∈ Ordinal.omega0.toZFSet →
      ∃! y : M, ∃ f : M, isIterSeq a f ∧ ZFSet.pair a.val y.val ∈ f.val := fun a ha ↦ by
    obtain ⟨α, hα, haEq⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    obtain ⟨f, hf⟩ := hex n
    have hmem : ZFSet.pair a.val (ZFSet.iteratedSUnion n x) ∈ f.val := haEq ▸ hsound n f hf n le_rfl
    have hyM : ZFSet.iteratedSUnion n x ∈ M := pair_right_mem htr (htr.mem_of_mem f.property hmem)
    have hae : a = ⟨(n : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem n⟩ :=
      Subtype.ext haEq.symm
    have hfa : isIterSeq a f := by rw [hae]; exact hf
    refine ⟨⟨_, hyM⟩, ⟨f, hfa, hmem⟩, fun y ⟨f', hf', hy'⟩ ↦ Subtype.ext ?_⟩
    have hsn := hsound n f' (hae ▸ hf') n le_rfl
    exact hf'.choose_spec.2.1.2 _ _ _ (haEq.symm ▸ hy') hsn
  obtain ⟨B, hBM, hB⟩ := hdefVal.replacement hZF.satisfiesReplacement hZF.stOmg0_toZFSet_mem huniq
  have htc : x.transitiveClosure = B.sUnion := by
    ext z
    rw [ZFSet.mem_transitiveClosure_iff, ZFSet.mem_sUnion]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨w, hwB, hzw⟩ ↦ ?_⟩
    · obtain ⟨f, hf⟩ := hex n
      have hmem := hsound n f hf n le_rfl
      have hyM := pair_right_mem htr (htr.mem_of_mem f.property hmem)
      exact ⟨ZFSet.iteratedSUnion n x, (hB _).mpr ⟨hyM, ⟨_, hrud.natCast_toZFSet_mem n⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), f, hf, hmem⟩, hn⟩
    · obtain ⟨_, a, ha, f, hf, hmem⟩ := (hB w).mp hwB
      obtain ⟨α, hα, haEq⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
      have hae : a = ⟨(n : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem n⟩ :=
        Subtype.ext haEq.symm
      have hEq : w = ZFSet.iteratedSUnion n x :=
        hf.choose_spec.2.1.2 _ _ _ (haEq.symm ▸ hmem) (hsound n f (hae ▸ hf) n le_rfl)
      exact ⟨n, hEq ▸ hzw⟩
  exact htc ▸ hrud.sUnion_mem hBM

/-- Internal rank-witness predicate: `T` is transitive and `f` assigns to every `u ∈ T` the
ordinal supremum of `{f(v) + 1 | v ∈ u}`. -/
def IsRankWitness (M : ZFClass.{u}) (T f : M) : Prop :=
  T.val.IsTransitive ∧ ZFSet.IsPartialFunc f.val ∧ f.val.dom = T.val ∧
  ∀ u : M, u.val ∈ T.val → ∀ α : M, ZFSet.pair u.val α.val ∈ f.val →
    α.val.IsOrdinal ∧
    ∀ β : M, β.val ∈ α.val ↔ ∃ v : M, v.val ∈ u.val ∧ ∃ γ : M,
      ZFSet.pair v.val γ.val ∈ f.val ∧ (β = γ ∨ β.val ∈ γ.val)

theorem isRankWitness_def (M : ZFClass.{u}) (T f : M) :
    M.IsRankWitness T f =
      (T.val.IsTransitive ∧ ZFSet.IsPartialFunc f.val ∧ f.val.dom = T.val ∧
        ∀ u : M, u.val ∈ T.val → ∀ α : M, ZFSet.pair u.val α.val ∈ f.val →
          α.val.IsOrdinal ∧
          ∀ β : M, β.val ∈ α.val ↔ ∃ v : M, v.val ∈ u.val ∧ ∃ γ : M,
            ZFSet.pair v.val γ.val ∈ f.val ∧ (β = γ ∨ β.val ∈ γ.val)) := rfl

theorem isDef_isRankWitness (hM : M.IsTransitiveClass) :
    M.StDef 2 (fun xs ↦ M.IsRankWitness (xs 0) (xs 1)) :=
  StDef.congr (fun xs ↦ by
    simp only [IsRankWitness, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr eq_comm Iff.rfl) <|
  ((isDef_isTransitive hM).relabel ![0]).and <|
  ((isDef_isPartialFunc hM).relabel ![1]).and <|
  ((isDef_isDom hM).relabel ![1, 0]).and <|
  StDef.all ((StDef.of_mem 0 1).imp (StDef.all (((isDef_pairMem hM).relabel ![1, 0, 3]).imp <|
    ((isDef_isOrd hM).relabel ![0]).and <|
    StDef.all ((StDef.of_mem 0 1).iff (StDef.ex ((StDef.of_mem 0 3).and
      (StDef.ex (((isDef_pairMem hM).relabel ![1, 0, 6]).and
        ((StDef.of_eq 2 0).or (StDef.of_mem 2 0))))))))))

private lemma isRankWitness_sound (hM : M.IsTransitiveClass) {T f : M}
    (hw : M.IsRankWitness T f) :
    ∀ u ∈ T.val, ∀ α, ZFSet.pair u α ∈ f.val → α = u.rank.toZFSet := by
  intro u
  induction u using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h u ih =>
    intro huT α hpair
    have huM : u ∈ M := hM.mem_of_mem T.property huT
    have hαM : α ∈ M := pair_right_mem hM (hM.mem_of_mem f.property hpair)
    obtain ⟨hαOrd, hαIff⟩ := hw.2.2.2 ⟨u, huM⟩ huT ⟨α, hαM⟩ hpair
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hzM := hM.mem_of_mem hαM hz
      obtain ⟨v, hvu, γ, hvγ, hβγ⟩ := (hαIff ⟨z, hzM⟩).mp hz
      have hvT : v.val ∈ T.val := hw.1.mem_trans hvu huT
      have hγEq : γ.val = v.val.rank.toZFSet := ih v.val (ZFSet.rank_lt_of_mem hvu) hvT γ.val hvγ
      have hzOrd : z.IsOrdinal := hαOrd.mem hz
      rw [← hzOrd.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff]
      rcases hβγ with hEq | hmem
      · have hze : z = v.val.rank.toZFSet := (congrArg Subtype.val hEq).trans hγEq
        rw [hze, Ordinal.rank_toZFSet]; exact ZFSet.rank_lt_of_mem hvu
      · rw [hγEq] at hmem
        have hlt : z.rank < v.val.rank := by
          rw [← Ordinal.toZFSet_mem_toZFSet_iff, hzOrd.toZFSet_rank_eq]; exact hmem
        exact hlt.trans (ZFSet.rank_lt_of_mem hvu)
    · obtain ⟨β, hβu, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨v, hvu, hβv⟩ := ZFSet.lt_rank_iff.mp hβu
      have hvT : v ∈ T.val := hw.1.mem_trans hvu huT
      obtain ⟨γ, hvγ⟩ := ZFSet.mem_dom_iff.mp (hw.2.2.1.symm ▸ hvT)
      have hγM : γ ∈ M := pair_right_mem hM (hM.mem_of_mem f.property hvγ)
      have hγEq : γ = v.rank.toZFSet := ih v (ZFSet.rank_lt_of_mem hvu) hvT γ hvγ
      have hβM : β.toZFSet ∈ M := by
        rcases hβv.eq_or_lt with rfl | hlt'
        · exact hγEq ▸ hγM
        · exact hM.mem_of_mem (hγEq ▸ hγM) (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt')
      refine (hαIff ⟨β.toZFSet, hβM⟩).mpr ⟨⟨v, hM.mem_of_mem huM hvu⟩, hvu, ⟨γ, hγM⟩, hvγ, ?_⟩
      rcases hβv.eq_or_lt with rfl | hlt'
      · exact .inl (Subtype.ext hγEq.symm)
      · exact .inr (hγEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt')

private lemma exists_isRankWitness (hZF : M.IsZFModel) (z : ZFSet.{u}) (hzM : z ∈ M) :
    ∃ T f : M, M.IsRankWitness T f ∧ z ∈ T.val := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  induction z using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h z ih =>
    let tc := z.transitiveClosure
    have htcM : tc ∈ M := hZF.stTransitiveClsre_mem hzM
    have hdefP : M.StDef 2 (fun xs ↦ ∃ α T f : M, M.IsRankWitness T f ∧
        (xs 0).val ∈ T.val ∧ ZFSet.pair (xs 0).val α.val ∈ f.val ∧
            (xs 1).val = ZFSet.pair (xs 0).val α.val) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (((isDef_isRankWitness htr).relabel ![1, 0]).and
        ((StDef.of_mem 3 1).and (((isDef_pairMem htr).relabel ![3, 2, 0]).and
          ((isDef_isPair htr).relabel ![3, 2, 4]))))))
    have huniq : ∀ u : M, u.val ∈ tc → ∃! p : M, ∃ α T f : M, M.IsRankWitness T f ∧
        u.val ∈ T.val ∧ ZFSet.pair u.val α.val ∈ f.val ∧ p.val = ZFSet.pair u.val α.val :=
            fun u hu ↦ by
      have hlt : u.val.rank < z.rank := by
        rw [← ZFSet.rank_transitiveClosure z]; exact ZFSet.rank_lt_of_mem hu
      obtain ⟨T, f, hTf, huT⟩ := ih u.val hlt u.property
      obtain ⟨α, huα⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ huT)
      have hαM : α ∈ M := pair_right_mem htr (htr.mem_of_mem f.property huα)
      refine ⟨⟨_, hrud.pair_mem u.property hαM⟩, ⟨⟨α, hαM⟩, T, f, hTf, huT, huα, rfl⟩,
        fun p ⟨α', T', f', hTf', huT', huα', hp⟩ ↦ Subtype.ext ?_⟩
      dsimp only
      rw [hp, isRankWitness_sound htr hTf' u.val huT' α'.val huα',
        isRankWitness_sound htr hTf u.val huT α huα]
    obtain ⟨f₀, hf₀M, hf₀⟩ := hdefP.replacement hZF.satisfiesReplacement htcM huniq
    have hf₀_iff : ∀ p, p ∈ f₀ ↔ ∃ u ∈ tc, p = ZFSet.pair u u.rank.toZFSet := fun p ↦ by
      rw [hf₀]
      refine ⟨fun ⟨_, u, hu, α, T, f, hTf, huT, huα, hp⟩ ↦
        ⟨u.val, hu, hp.trans (by rw [isRankWitness_sound htr hTf u.val huT α.val huα])⟩,
        fun ⟨u, hu, hp⟩ ↦ ?_⟩
      have huM := htr.mem_of_mem htcM hu
      have hlt : u.rank < z.rank := by
        rw [← ZFSet.rank_transitiveClosure z]; exact ZFSet.rank_lt_of_mem hu
      obtain ⟨T, f, hTf, huT⟩ := ih u hlt huM
      obtain ⟨α, huα⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ huT)
      have hαM := pair_right_mem htr (htr.mem_of_mem f.property huα)
      have hαEq := isRankWitness_sound htr hTf u huT α huα
      exact ⟨hp ▸ hrud.pair_mem huM (hαEq ▸ hαM), ⟨u, huM⟩, hu, ⟨α, hαM⟩, T, f, hTf, huT, huα,
        hp.trans (by dsimp only; rw [hαEq])⟩
    have hdefSucc : M.StDef 2 (fun xs ↦ ∃ α : M, ZFSet.pair (xs 0).val α.val ∈ f₀ ∧
        (xs 1).val = insert α.val α.val) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex ((stDef_pairMem_const htr ⟨f₀, hf₀M⟩ 1 0).and
        ((isDef_isInsert htr).relabel ![0, 0, 2]))
    have huniqS : ∀ y : M, y.val ∈ z → ∃! s : M, ∃ α : M,
        ZFSet.pair y.val α.val ∈ f₀ ∧ s.val = insert α.val α.val := fun y hy ↦ by
      have hytc : y.val ∈ tc := ZFSet.mem_transitiveClosure_of_mem hy
      have hp : ZFSet.pair y.val y.val.rank.toZFSet ∈ f₀ := (hf₀_iff _).mpr ⟨y.val, hytc, rfl⟩
      have hrM := pair_right_mem htr (htr.mem_of_mem hf₀M hp)
      refine ⟨⟨_, hrud.insert_mem hrM hrM⟩, ⟨⟨_, hrM⟩, hp, rfl⟩,
        fun s ⟨α, hαp, hs⟩ ↦ Subtype.ext ?_⟩
      obtain ⟨u, _, hEq⟩ := (hf₀_iff _).mp hαp
      obtain ⟨rfl, hαEq⟩ := ZFSet.pair_injective hEq
      rw [hs, hαEq]
    obtain ⟨S, hSM, hS⟩ := hdefSucc.replacement hZF.satisfiesReplacement hzM huniqS
    have hzRankEq : z.rank.toZFSet = S.sUnion := by
      ext w
      rw [ZFSet.mem_sUnion]
      refine ⟨fun hw ↦ ?_, fun ⟨s, hsS, hws⟩ ↦ ?_⟩
      · obtain ⟨β, hβz, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
        obtain ⟨y, hyz, hβy⟩ := ZFSet.lt_rank_iff.mp hβz
        have hytc := ZFSet.mem_transitiveClosure_of_mem hyz
        have hp := (hf₀_iff _).mpr ⟨y, hytc, rfl⟩
        have hrM := pair_right_mem htr (htr.mem_of_mem hf₀M hp)
        refine ⟨insert y.rank.toZFSet y.rank.toZFSet, (hS _).mpr ⟨hrud.insert_mem hrM hrM,
          ⟨y, htr.mem_of_mem hzM hyz⟩, hyz, ⟨_, hrM⟩, hp, rfl⟩, ?_⟩
        rw [← Ordinal.toZFSet_add_one, Ordinal.toZFSet_mem_toZFSet_iff, Order.lt_add_one_iff]
        exact hβy
      · obtain ⟨_, y, hyz, α, hαp, hs⟩ := (hS s).mp hsS
        obtain ⟨u, _, hEq⟩ := (hf₀_iff _).mp hαp
        obtain ⟨rfl, hαEq⟩ := ZFSet.pair_injective hEq
        have hws' : w ∈ (y.val.rank + 1).toZFSet := by
          rw [Ordinal.toZFSet_add_one, ← hαEq, ← hs]; exact hws
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hws'
        rw [Order.lt_add_one_iff] at hβ
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβ.trans_lt (ZFSet.rank_lt_of_mem hyz))
    have hzRankM : z.rank.toZFSet ∈ M := hzRankEq ▸ hrud.sUnion_mem hSM
    have hzNotTc : z ∉ tc := fun h ↦
      (lt_irrefl z.rank) (by simpa [tc, ZFSet.rank_transitiveClosure] using ZFSet.rank_lt_of_mem h)
    have hf₀P : ZFSet.IsPartialFunc f₀ :=
      ⟨fun p hp ↦ let ⟨u, _, hEq⟩ := (hf₀_iff p).mp hp; ⟨u, u.rank.toZFSet, hEq⟩,
       fun a b₁ b₂ h1 h2 ↦ by
         obtain ⟨u₁, _, e1⟩ := (hf₀_iff _).mp h1; obtain ⟨u₂, _, e2⟩ := (hf₀_iff _).mp h2
         obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e1; obtain ⟨hEq, rfl⟩ := ZFSet.pair_injective e2
         rw [hEq]⟩
    have hf₀Dom : f₀.dom = tc := by
      ext u; rw [ZFSet.mem_dom_iff]
      exact ⟨fun ⟨b, hb⟩ ↦ let ⟨u', hu', e⟩ := (hf₀_iff _).mp hb; (ZFSet.pair_injective e).1 ▸ hu',
        fun hu ↦ ⟨u.rank.toZFSet, (hf₀_iff _).mpr ⟨u, hu, rfl⟩⟩⟩
    let T : ZFSet.{u} := insert z tc
    let f : ZFSet.{u} := insert (ZFSet.pair z z.rank.toZFSet) f₀
    refine ⟨⟨T, hrud.insert_mem hzM htcM⟩, ⟨f, hrud.insert_mem (hrud.pair_mem hzM hzRankM) hf₀M⟩,
      ⟨?_, hf₀P.insert_mem_iff (hf₀Dom.symm ▸ hzNotTc), ?_, fun u huT α hpair ↦ ?_⟩,
      ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    · intro y hy w hw
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hytc
      · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_transitiveClosure_of_mem hw)
      · exact ZFSet.mem_insert_of_mem _ ((ZFSet.isTransitive_transitiveClosure z).mem_trans hw hytc)
    · ext a; simp only [T, f, ZFSet.mem_dom_iff, ZFSet.mem_insert_iff]
      refine ⟨fun ⟨b, h⟩ ↦ h.elim (fun e ↦ .inl (ZFSet.pair_injective e).1)
          (fun hb ↦ .inr (hf₀Dom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hb⟩)),
        fun h ↦ h.elim (fun e ↦ ⟨_, .inl (by rw [e])⟩)
          (fun ha ↦ ⟨a.rank.toZFSet, .inr ((hf₀_iff _).mpr ⟨a, ha, rfl⟩)⟩)⟩
    · have hαEq : α.val = u.val.rank.toZFSet := by
        rcases ZFSet.mem_insert_iff.mp hpair with hEq | hp0
        · obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2]
        · obtain ⟨u', _, hEq⟩ := (hf₀_iff _).mp hp0
          obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2]
      rw [hαEq]
      refine ⟨ZFSet.isOrdinal_toZFSet _, fun β ↦ ⟨fun hβ ↦ ?_, fun ⟨v, hvu, γ, hvγ, hβγ⟩ ↦ ?_⟩⟩
      · obtain ⟨η, hη, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        obtain ⟨v, hvu, hηv⟩ := ZFSet.lt_rank_iff.mp hη
        have hvtc : v ∈ tc := by
          rcases ZFSet.mem_insert_iff.mp huT with rfl | hutc
          · exact ZFSet.mem_transitiveClosure_of_mem hvu
          · exact (ZFSet.isTransitive_transitiveClosure z).mem_trans hvu hutc
        have hvp : ZFSet.pair v v.rank.toZFSet ∈ f :=
          ZFSet.mem_insert_of_mem _ ((hf₀_iff _).mpr ⟨v, hvtc, rfl⟩)
        have hvrM := pair_right_mem htr
          (htr.mem_of_mem (hrud.insert_mem (hrud.pair_mem hzM hzRankM) hf₀M) hvp)
        refine ⟨⟨v, htr.mem_of_mem u.property hvu⟩, hvu, ⟨_, hvrM⟩, hvp, ?_⟩
        rcases hηv.eq_or_lt with rfl | hlt
        · exact .inl (Subtype.ext hβEq.symm)
        · exact .inr (hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      · have hγEq : γ.val = v.val.rank.toZFSet := by
          rcases ZFSet.mem_insert_iff.mp hvγ with hEq | hp0
          · obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2]
          · obtain ⟨v', _, hEq⟩ := (hf₀_iff _).mp hp0
            obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2]
        rcases hβγ with rfl | hmem
        · rw [hγEq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem hvu)
        · rw [hγEq] at hmem
          obtain ⟨η, hη, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hmem
          exact hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hη.trans (ZFSet.rank_lt_of_mem hvu))

/-- Every element `x ∈ M` of a transitive `ZF`-model class `M` has `x.rank.toZFSet ∈ M`. -/
theorem IsZFModel.stRk_toZFSet_mem (hZF : M.IsZFModel) {x : ZFSet.{u}} (hx : x ∈ M) :
    x.rank.toZFSet ∈ M := by
  obtain ⟨T, f, hTf, hxT⟩ := exists_isRankWitness hZF x hx
  obtain ⟨α, hpair⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ hxT)
  exact isRankWitness_sound hZF.isTransitiveClass hTf x hxT α hpair ▸
    pair_right_mem hZF.isTransitiveClass (hZF.isTransitiveClass.mem_of_mem f.property hpair)

/-- The von Neumann rank function `y = x.rank.toZFSet` is first-order definable over any
transitive `ZF`-model class `M`. -/
theorem isDef_isRank (hZF : M.IsZFModel) :
    M.StDef 2 (fun xs ↦ (xs 1).val = (xs 0).val.rank.toZFSet) := by
  let htr := hZF.isTransitiveClass
  refine StDef.congr (fun xs ↦ ?_) <|
    StDef.ex (StDef.ex (((isDef_isRankWitness htr).relabel ![1, 0]).and
      ((StDef.of_mem 2 1).and ((isDef_pairMem htr).relabel ![2, 3, 0]))))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun h ↦ ?_, fun ⟨T, f, hTf, hxT, hp⟩ ↦ isRankWitness_sound htr hTf _ hxT _ hp⟩
  obtain ⟨T, f, hTf, hxT⟩ := exists_isRankWitness hZF (xs 0).val (xs 0).property
  obtain ⟨α, hp⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ hxT)
  have hαEq := isRankWitness_sound htr hTf _ hxT α hp
  exact ⟨T, f, hTf, hxT, (h.trans hαEq.symm) ▸ hp⟩

/-- Recursive sequence predicate: `F` is a partial function on the ordinal `δ` whose value at each
`α ∈ δ` satisfies `Step α (F ↾ α) (F(α))`. -/
def IsRecSeq (M : ZFClass.{u}) (Step : M → M → M → Prop) (δ F : M) : Prop :=
  δ.val.IsOrdinal ∧ ZFSet.IsPartialFunc F.val ∧ F.val.dom = δ.val ∧
  ∀ α : M, α.val ∈ δ.val → ∀ g y : M, g.val = ZFSet.funcRestrict F.val α.val →
    ZFSet.pair α.val y.val ∈ F.val → Step α g y

theorem isRecSeq_def (M : ZFClass.{u}) (Step : M → M → M → Prop) (δ F : M) :
    M.IsRecSeq Step δ F =
      (δ.val.IsOrdinal ∧ ZFSet.IsPartialFunc F.val ∧ F.val.dom = δ.val ∧
        ∀ α : M, α.val ∈ δ.val → ∀ g y : M, g.val = ZFSet.funcRestrict F.val α.val →
          ZFSet.pair α.val y.val ∈ F.val → Step α g y) := rfl

theorem isDef_isRecSeq (hM : M.IsTransitiveClass) {Step : M → M → M → Prop}
    (hStep : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2))) :
    M.StDef 2 (fun xs ↦ M.IsRecSeq Step (xs 0) (xs 1)) :=
  StDef.congr (fun xs ↦ by
    simp only [IsRecSeq, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr eq_comm Iff.rfl) <|
  ((isDef_isOrd hM).relabel ![0]).and <|
  ((isDef_isPartialFunc hM).relabel ![1]).and <|
  ((isDef_isDom hM).relabel ![1, 0]).and <|
  StDef.all ((StDef.of_mem 0 1).imp (StDef.all (StDef.all
    (((isDef_isFuncRestrict hM).relabel ![4, 2, 1]).imp
      (((isDef_pairMem hM).relabel ![2, 0, 4]).imp (hStep.relabel ![2, 1, 0]))))))

private lemma isRecSeq_restrict (hZF : M.IsZFModel) {Step : M → M → M → Prop}
    {δ α : Ordinal.{u}} (hαδ : α ≤ δ) (hδM : δ.toZFSet ∈ M) {F : M}
    (hF : M.IsRecSeq Step ⟨δ.toZFSet, hδM⟩ F) :
    M.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hαδ hδM⟩
      ⟨ZFSet.funcRestrict F.val α.toZFSet,
        hZF.funcRestrict_mem F.property (hZF.stToZFSet_mm_ofle hαδ hδM)⟩ := by
  have hFdom : F.val.dom = δ.toZFSet := hF.2.2.1
  have hsub : α.toZFSet ⊆ F.val.dom := by
    rw [hFdom]; intro z hz
    obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβα.trans_le hαδ)
  refine ⟨ZFSet.isOrdinal_toZFSet α, hF.2.1.restrict, ZFSet.IsPartialFunc.dom_funcRestrict hsub,
    fun β hβα g y hg hpair ↦ ?_⟩
  have hpairF : ZFSet.pair β.val y.val ∈ F.val := (ZFSet.pair_mem_funcRestrict_iff.mp hpair).1
  have hβδ : β.val ∈ δ.toZFSet := hFdom ▸ hsub hβα
  have hgEq : g.val = ZFSet.funcRestrict F.val β.val := by
    rw [hg]; ext p
    simp only [ZFSet.mem_funcRestrict_iff]
    refine ⟨fun ⟨⟨hpf, _⟩, a, ha, b, hp⟩ ↦ ⟨hpf, a, ha, b, hp⟩,
      fun ⟨hpf, a, ha, b, hp⟩ ↦ ⟨⟨hpf, a, (ZFSet.isOrdinal_toZFSet α).isTransitive.mem_trans ha hβα,
        b, hp⟩, a, ha, b, hp⟩⟩
  exact hF.2.2.2 β hβδ g y hgEq hpairF

/-- **General Ordinal Transfinite Recursion in `IsZFModel`**: for any ordinal `θ` with
`θ.toZFSet ∈ M` and any first-order definable step relation `Step α g y` that uniquely determines
`y ∈ M` whenever `α < θ` and `g` is a valid recursion sequence on `α`, there exists a unique
recursion sequence `F ∈ M` on `θ`. -/
theorem IsZFModel.transfiniteRecursion (hZF : M.IsZFModel) {θ : Ordinal.{u}} (hθM : θ.toZFSet ∈ M)
    {Step : M → M → M → Prop}
    (hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)))
    (hStep : ∀ (α : Ordinal.{u}) (hα : α < θ) (g : M),
      M.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hθM⟩ g →
      ∃! y : M, Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hθM⟩ g y) :
    ∃! F : M, M.IsRecSeq Step ⟨θ.toZFSet, hθM⟩ F := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have huniq_all : ∀ (δ : Ordinal.{u}) (hδ : δ ≤ θ) (F₁ F₂ : M),
      M.IsRecSeq Step ⟨δ.toZFSet, hZF.stToZFSet_mm_ofle hδ hθM⟩ F₁ →
      M.IsRecSeq Step ⟨δ.toZFSet, hZF.stToZFSet_mm_ofle hδ hθM⟩ F₂ → F₁ = F₂ := by
    intro δ hδ F₁ F₂ hF₁ hF₂
    have hF₁dom : F₁.val.dom = δ.toZFSet := hF₁.2.2.1
    have hF₂dom : F₂.val.dom = δ.toZFSet := hF₂.2.2.1
    have hval : ∀ α < δ, ∀ y₁ y₂, ZFSet.pair α.toZFSet y₁ ∈ F₁.val →
        ZFSet.pair α.toZFSet y₂ ∈ F₂.val → y₁ = y₂ := by
      intro α
      induction α using WellFoundedLT.induction with
      | ind α ih =>
        intro hαδ y₁ y₂ h1 h2
        have hαM := hZF.stToZFSet_mm_ofle (hαδ.le.trans hδ) hθM
        have hrestEq : ZFSet.funcRestrict F₁.val α.toZFSet =
            ZFSet.funcRestrict F₂.val α.toZFSet := by
          ext p
          simp only [ZFSet.mem_funcRestrict_iff]
          refine ⟨fun ⟨hp1, a, ha, b, hEq⟩ ↦ ?_, fun ⟨hp2, a, ha, b, hEq⟩ ↦ ?_⟩
          · obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
            obtain ⟨b', hb'⟩ := ZFSet.mem_dom_iff.mp (hF₂dom.symm ▸
              Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβα.trans hαδ))
            have hbb' := ih β hβα (hβα.trans hαδ) b b' (hEq ▸ hp1) hb'
            exact ⟨hEq ▸ hbb' ▸ hb', β.toZFSet, ha, b, hEq⟩
          · obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
            obtain ⟨b', hb'⟩ := ZFSet.mem_dom_iff.mp (hF₁dom.symm ▸
              Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβα.trans hαδ))
            have hbb' := ih β hβα (hβα.trans hαδ) b' b hb' (hEq ▸ hp2)
            exact ⟨hEq ▸ hbb'.symm ▸ hb', β.toZFSet, ha, b, hEq⟩
        let g₁ : M := ⟨ZFSet.funcRestrict F₁.val α.toZFSet, hZF.funcRestrict_mem F₁.property hαM⟩
        have hg₁ : M.IsRecSeq Step ⟨α.toZFSet, hαM⟩ g₁ :=
          isRecSeq_restrict hZF hαδ.le (hZF.stToZFSet_mm_ofle hδ hθM) hF₁
        have hy₁M := pair_right_mem htr (htr.mem_of_mem F₁.property h1)
        have hy₂M := pair_right_mem htr (htr.mem_of_mem F₂.property h2)
        have hs1 := hF₁.2.2.2 ⟨α.toZFSet, hαM⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαδ)
          g₁ ⟨y₁, hy₁M⟩ rfl h1
        have hs2 := hF₂.2.2.2 ⟨α.toZFSet, hαM⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hαδ)
          g₁ ⟨y₂, hy₂M⟩ hrestEq h2
        exact congrArg Subtype.val ((hStep α (hαδ.trans_le hδ) g₁ hg₁).unique hs1 hs2)
    refine Subtype.ext (ZFSet.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)
    · obtain ⟨a, b, rfl⟩ := hF₁.2.1.1 p hp
      have ha : a ∈ δ.toZFSet := hF₁dom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hp⟩
      obtain ⟨α, hαδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨b₂, hb₂⟩ := ZFSet.mem_dom_iff.mp (hF₂dom.symm ▸ ha)
      exact (hval α hαδ b b₂ hp hb₂).symm ▸ hb₂
    · obtain ⟨a, b, rfl⟩ := hF₂.2.1.1 p hp
      have ha : a ∈ δ.toZFSet := hF₂dom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hp⟩
      obtain ⟨α, hαδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨b₁, hb₁⟩ := ZFSet.mem_dom_iff.mp (hF₁dom.symm ▸ ha)
      exact (hval α hαδ b₁ b hb₁ hp) ▸ hb₁
  have hex_all : ∀ (δ : Ordinal.{u}) (hδ : δ ≤ θ),
      ∃ F : M, M.IsRecSeq Step ⟨δ.toZFSet, hZF.stToZFSet_mm_ofle hδ hθM⟩ F := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro _
      refine ⟨⟨∅, hrud.empty_mem⟩, ZFSet.isOrdinal_toZFSet 0, ZFSet.isPartialFunc_empty, ?_,
        fun α hα ↦ ?_⟩
      · ext a; simp [Ordinal.toZFSet_zero]
      · exact (ZFSet.notMem_empty _ (Ordinal.toZFSet_zero ▸
          show α.val ∈ (0 : Ordinal.{u}).toZFSet from hα)).elim
    | add_one β ih =>
      intro hβ1
      have hβθ : β < θ := (lt_add_one β).trans_le hβ1
      have hβM := hZF.stToZFSet_mm_ofle hβθ.le hθM
      obtain ⟨F, hF⟩ := ih hβθ.le
      have hFdom : F.val.dom = β.toZFSet := hF.2.2.1
      obtain ⟨y, hy, _⟩ := hStep β hβθ F hF
      have hnotDom : β.toZFSet ∉ F.val.dom := hFdom.symm ▸ ZFSet.mem_irrefl _
      let F' : M := ⟨insert (ZFSet.pair β.toZFSet y.val) F.val,
        hrud.insert_mem (hrud.pair_mem hβM y.property) F.property⟩
      refine ⟨F', ZFSet.isOrdinal_toZFSet (β + 1), hF.2.1.insert_mem_iff hnotDom, ?_,
        fun α hα g z hg hpair ↦ ?_⟩
      · ext a; simp only [F', ZFSet.mem_dom_iff, ZFSet.mem_insert_iff, Ordinal.toZFSet_add_one]
        refine ⟨fun ⟨b, h⟩ ↦ h.elim (fun e ↦ .inl (ZFSet.pair_injective e).1)
            (fun hb ↦ .inr (hFdom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hb⟩)),
          fun h ↦ h.elim (fun e ↦ ⟨y.val, .inl (by rw [e])⟩) fun ha ↦
            let ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp (hFdom.symm ▸ ha); ⟨b, .inr hb⟩⟩
      · rcases (by simpa [Ordinal.toZFSet_add_one] using hα :
          α.val = β.toZFSet ∨ α.val ∈ β.toZFSet) with
          hαEq | hαβ
        · have hzEq : z = y := by
            rcases ZFSet.mem_insert_iff.mp hpair with hEq | hpF
            · exact Subtype.ext (ZFSet.pair_injective hEq).2
            · exact (hnotDom (ZFSet.mem_dom_iff.mpr ⟨z.val, hαEq ▸ hpF⟩)).elim
          have hgEq : g = F := Subtype.ext (by
            rw [hg, hαEq]; ext p; simp only [F', ZFSet.mem_funcRestrict_iff, ZFSet.mem_insert_iff]
            refine ⟨fun ⟨hp, a, ha, b, hEq⟩ ↦ hp.elim (fun e ↦ ?_) id, fun hp ↦ ?_⟩
            · exact (ZFSet.mem_irrefl β.toZFSet
                ((ZFSet.pair_injective (e.symm.trans hEq)).1 ▸ ha)).elim
            · obtain ⟨a, b, rfl⟩ := hF.2.1.1 p hp
              exact ⟨.inr hp, a, hFdom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hp⟩, b, rfl⟩)
          have hαSub : α = ⟨β.toZFSet, hβM⟩ := Subtype.ext hαEq
          rw [hαSub, hgEq, hzEq]; exact hy
        · have hpairF : ZFSet.pair α.val z.val ∈ F.val :=
            (ZFSet.mem_insert_iff.mp hpair).resolve_left fun hEq ↦
              ZFSet.mem_irrefl β.toZFSet ((ZFSet.pair_injective hEq).1 ▸ hαβ)
          have hgEq : g.val = ZFSet.funcRestrict F.val α.val := by
            rw [hg]; ext p; simp only [F', ZFSet.mem_funcRestrict_iff, ZFSet.mem_insert_iff]
            refine ⟨fun ⟨hp, a, ha, b, hEq⟩ ↦ ⟨hp.resolve_left fun e ↦ ?_, a, ha, b, hEq⟩,
              fun ⟨hp, a, ha, b, hEq⟩ ↦ ⟨.inr hp, a, ha, b, hEq⟩⟩
            have hβa : β.toZFSet ∈ α.val := (ZFSet.pair_injective (e.symm.trans hEq)).1 ▸ ha
            exact ZFSet.mem_irrefl β.toZFSet
              ((ZFSet.isOrdinal_toZFSet β).isTransitive.mem_trans hβa hαβ)
          exact hF.2.2.2 α hαβ g z hgEq hpairF
    | limit η hη ih =>
      intro hηθ
      have hηM := hZF.stToZFSet_mm_ofle hηθ hθM
      have hdefRec := isDef_isRecSeq htr hStepDef
      have hdefP : M.StDef 2 (fun xs ↦ ∃ d G y : M, d.val = insert (xs 0).val (xs 0).val ∧
          M.IsRecSeq Step d G ∧ ZFSet.pair (xs 0).val y.val ∈ G.val ∧
          (xs 1).val = ZFSet.pair (xs 0).val y.val) :=
        StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]) <|
        StDef.ex (StDef.ex (StDef.ex (((isDef_isInsert htr).relabel ![3, 3, 2]).and
          ((hdefRec.relabel ![2, 1]).and (((isDef_pairMem htr).relabel ![3, 0, 1]).and
            ((isDef_isPair htr).relabel ![3, 0, 4]))))))
      have huniq : ∀ x : M, x.val ∈ η.toZFSet → ∃! p : M, ∃ d G y : M,
          d.val = insert x.val x.val ∧ M.IsRecSeq Step d G ∧ ZFSet.pair x.val y.val ∈ G.val ∧
          p.val = ZFSet.pair x.val y.val := fun x hx ↦ by
        obtain ⟨α, hαη, hxEq⟩ := Ordinal.mem_toZFSet_iff.mp hx
        have hα1η : α + 1 < η := hη.succ_lt hαη
        obtain ⟨G, hG⟩ := ih (α + 1) hα1η (hα1η.le.trans hηθ)
        have hGdom : G.val.dom = (α + 1).toZFSet := hG.2.2.1
        have hdEq : (α + 1).toZFSet = insert x.val x.val := by rw [← hxEq, Ordinal.toZFSet_add_one]
        obtain ⟨y, hxy⟩ := ZFSet.mem_dom_iff.mp (hGdom.symm ▸
          (hxEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one α)))
        have hyM := pair_right_mem htr (htr.mem_of_mem G.property hxy)
        refine ⟨⟨_, hrud.pair_mem x.property hyM⟩,
          ⟨⟨_, hZF.stToZFSet_mm_ofle (hα1η.le.trans hηθ) hθM⟩, G, ⟨y, hyM⟩, hdEq, hG, hxy, rfl⟩,
          fun p ⟨d', G', y', hd', hG', hxy', hp⟩ ↦ Subtype.ext ?_⟩
        have hdSub : d' = ⟨(α + 1).toZFSet, hZF.stToZFSet_mm_ofle (hα1η.le.trans hηθ) hθM⟩ :=
          Subtype.ext (hd'.trans hdEq.symm)
        have hGEq : G' = G := huniq_all (α + 1) (hα1η.le.trans hηθ) G' G (hdSub ▸ hG') hG
        dsimp only; rw [hp, hG.2.1.2 x.val y'.val y (hGEq ▸ hxy') hxy]
      obtain ⟨F, hFM, hF⟩ := hdefP.replacement hZF.satisfiesReplacement hηM huniq
      have hF_iff : ∀ a b, ZFSet.pair a b ∈ F ↔ ∃ α, ∃ hαη : α < η, a = α.toZFSet ∧
          ∀ G : M, M.IsRecSeq Step ⟨(α + 1).toZFSet,
            hZF.stToZFSet_mm_ofle ((hη.succ_lt hαη).le.trans hηθ) hθM⟩ G →
            ZFSet.pair α.toZFSet b ∈ G.val := fun a b ↦ by
        rw [hF]
        refine ⟨fun ⟨_, x, hx, d, G, y, hd, hG, hxy, hp⟩ ↦ ?_, fun ⟨α, hαη, ha, hall⟩ ↦ ?_⟩
        · obtain ⟨α, hαη, hxEq⟩ := Ordinal.mem_toZFSet_iff.mp hx
          obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective hp
          refine ⟨α, hαη, haEq.trans hxEq.symm, fun G' hG' ↦ ?_⟩
          have hdSub : d = ⟨(α + 1).toZFSet,
              hZF.stToZFSet_mm_ofle ((hη.succ_lt hαη).le.trans hηθ) hθM⟩ :=
            Subtype.ext (hd.trans (by dsimp only; rw [← hxEq, Ordinal.toZFSet_add_one]))
          have hGEq := huniq_all (α + 1) ((hη.succ_lt hαη).le.trans hηθ) G G' (hdSub ▸ hG) hG'
          exact hbEq ▸ hGEq ▸ hxEq ▸ hxy
        · have hα1η := hη.succ_lt hαη
          obtain ⟨G, hG⟩ := ih (α + 1) hα1η (hα1η.le.trans hηθ)
          have hab := hall G hG
          have hbM := pair_right_mem htr (htr.mem_of_mem G.property hab)
          have hαM := hZF.stToZFSet_mm_ofle (hαη.le.trans hηθ) hθM
          exact ⟨ha ▸ hrud.pair_mem hαM hbM, ⟨α.toZFSet, hαM⟩,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hαη,
            ⟨(α + 1).toZFSet, hZF.stToZFSet_mm_ofle (hα1η.le.trans hηθ) hθM⟩,
            G, ⟨b, hbM⟩, Ordinal.toZFSet_add_one α, hG, hab, by dsimp only; rw [ha]⟩
      have hFP : ZFSet.IsPartialFunc F := by
        refine ⟨fun p hp ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
        · obtain ⟨_, x, _, _, _, y, _, _, _, hp⟩ := (hF p).mp hp; exact ⟨x.val, y.val, hp⟩
        · obtain ⟨α₁, hα₁, rfl, hall₁⟩ := (hF_iff a b₁).mp h1
          obtain ⟨α₂, hα₂, hEq, hall₂⟩ := (hF_iff _ b₂).mp h2
          obtain rfl : α₁ = α₂ := Ordinal.toZFSet_injective hEq
          obtain ⟨G, hG⟩ := ih (α₁ + 1) (hη.succ_lt hα₁) ((hη.succ_lt hα₁).le.trans hηθ)
          exact hG.2.1.2 _ _ _ (hall₁ G hG) (hall₂ G hG)
      have hFDom : F.dom = η.toZFSet := by
        ext a; rw [ZFSet.mem_dom_iff]
        refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ha ↦ ?_⟩
        · obtain ⟨α, hαη, rfl, _⟩ := (hF_iff a b).mp hb
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hαη
        · obtain ⟨α, hαη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          obtain ⟨G, hG⟩ := ih (α + 1) (hη.succ_lt hαη) ((hη.succ_lt hαη).le.trans hηθ)
          have hGdom : G.val.dom = (α + 1).toZFSet := hG.2.2.1
          obtain ⟨b, hb⟩ := ZFSet.mem_dom_iff.mp (hGdom.symm ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one α))
          refine ⟨b, (hF_iff _ _).mpr ⟨α, hαη, rfl, fun G' hG' ↦ ?_⟩⟩
          exact (huniq_all (α + 1) ((hη.succ_lt hαη).le.trans hηθ) G G' hG hG') ▸ hb
      refine ⟨⟨F, hFM⟩, ZFSet.isOrdinal_toZFSet η, hFP, hFDom, fun α hα g y hg hpair ↦ ?_⟩
      obtain ⟨β, hβη, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp hα
      have hβ1η := hη.succ_lt hβη
      obtain ⟨G, hG⟩ := ih (β + 1) hβ1η (hβ1η.le.trans hηθ)
      obtain ⟨β', hβ'η, hβEq, hall⟩ := (hF_iff α.val y.val).mp hpair
      obtain rfl : β = β' := Ordinal.toZFSet_injective (hαEq.trans hβEq)
      have hpairG : ZFSet.pair α.val y.val ∈ G.val := hαEq ▸ hall G hG
      have hgEq : g.val = ZFSet.funcRestrict G.val α.val := by
        rw [hg, ← hαEq]; ext p
        simp only [ZFSet.mem_funcRestrict_iff]
        refine ⟨fun ⟨hpF, a, ha, b, hEq⟩ ↦ ?_, fun ⟨hpG, a, ha, b, hEq⟩ ↦ ?_⟩
        · obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          obtain ⟨γ', _, hγEq, hallγ⟩ := (hF_iff γ.toZFSet b).mp (hEq ▸ hpF)
          obtain rfl : γ = γ' := Ordinal.toZFSet_injective hγEq
          have hGrest := isRecSeq_restrict hZF (Order.add_one_le_of_lt (hγβ.trans (lt_add_one β)))
            (hZF.stToZFSet_mm_ofle (hβ1η.le.trans hηθ) hθM) hG
          have hpairR := hallγ _ hGrest
          exact ⟨hEq ▸ (ZFSet.pair_mem_funcRestrict_iff.mp hpairR).1, γ.toZFSet, ha, b, hEq⟩
        · obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
          have hGrest := isRecSeq_restrict hZF (Order.add_one_le_of_lt (hγβ.trans (lt_add_one β)))
            (hZF.stToZFSet_mm_ofle (hβ1η.le.trans hηθ) hθM) hG
          have hpairF : ZFSet.pair γ.toZFSet b ∈ F := (hF_iff _ _).mpr ⟨γ, hγβ.trans hβη, rfl,
            fun G' hG' ↦ by
              have hEqG := huniq_all (γ + 1) ((hη.succ_lt (hγβ.trans hβη)).le.trans hηθ) _ G'
                hGrest hG'
              exact hEqG ▸ ZFSet.pair_mem_funcRestrict_iff.mpr
                ⟨hEq ▸ hpG, Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one γ)⟩⟩
          exact ⟨hEq ▸ hpairF, γ.toZFSet, ha, b, hEq⟩
      exact hG.2.2.2 α (hαEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one β)) g y hgEq hpairG
  obtain ⟨F, hF⟩ := hex_all θ le_rfl
  exact ⟨F, hF, fun F' hF' ↦ huniq_all θ le_rfl F' F hF' hF⟩

private lemma mem_rankSlice_iff_exists_subset (hM : M.IsTransitiveClass)
    {β : Ordinal.{u}} {z : ZFSet.{u}} (hzM : z ∈ M) :
    z ∈ rankSlice M β ↔ ∃ γ < β, z ⊆ rankSlice M γ := by
  rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann, and_iff_left hzM]
  refine ⟨fun hlt ↦ ⟨z.rank, hlt, fun u hu ↦ mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hu), hM.mem_of_mem hzM hu⟩⟩,
    fun ⟨γ, hγ, hsub⟩ ↦ (ZFSet.subset_vonNeumann.mp fun u hu ↦
      (mem_rankSlice_iff.mp (hsub hu)).1).trans_lt hγ⟩

/-- Every rank slice `rankSlice M α = M ∩ V_α` belongs to `M` whenever `α.toZFSet ∈ M` in a
transitive `ZF`-model class `M`. -/
theorem IsZFModel.stRnkSlic_mem (hZF : M.IsZFModel) {α : Ordinal.{u}} (hαM : α.toZFSet ∈ M) :
    rankSlice M α ∈ M := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let Step : M → M → M → Prop := fun β g v ↦
    ∀ z : M, z.val ∈ v.val ↔
        ∃ γ w : M, γ.val ∈ β.val ∧ ZFSet.pair γ.val w.val ∈ g.val ∧ z.val ⊆ w.val
  have hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) :=
    StDef.congr (fun xs ↦ by
      simp only [Step, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    StDef.all ((StDef.of_mem 0 3).iff (StDef.ex (StDef.ex ((StDef.of_mem 1 3).and
      (((isDef_pairMem htr).relabel ![1, 0, 4]).and ((isDef_sub htr).relabel ![2, 0]))))))
  have hsound : ∀ (δ : Ordinal.{u}) (hδ : δ ≤ α + 1) (g : M),
      M.IsRecSeq Step ⟨δ.toZFSet, hZF.stToZFSet_mm_ofle hδ
        (Ordinal.toZFSet_add_one α ▸ hrud.insert_mem hαM hαM)⟩ g →
      ∀ γ < δ, ∀ w, ZFSet.pair γ.toZFSet w ∈ g.val → w = rankSlice M γ := by
    intro δ hδ g hg γ
    have hgDom : g.val.dom = δ.toZFSet := hg.2.2.1
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro hγδ w hw
      have hγM := hZF.stToZFSet_mm_ofle (hγδ.le.trans hδ)
        (Ordinal.toZFSet_add_one α ▸ hrud.insert_mem hαM hαM)
      have hwM := pair_right_mem htr (htr.mem_of_mem g.property hw)
      have hstep := hg.2.2.2 ⟨γ.toZFSet, hγM⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγδ)
        ⟨ZFSet.funcRestrict g.val γ.toZFSet, hZF.funcRestrict_mem g.property hγM⟩ ⟨w, hwM⟩ rfl hw
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzM := htr.mem_of_mem hwM hz
        obtain ⟨ξ, u, hξγ, hξu, hzu⟩ := (hstep ⟨z, hzM⟩).mp hz
        obtain ⟨ζ, hζγ, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp hξγ
        have hξuG := (ZFSet.pair_mem_funcRestrict_iff.mp hξu).1
        have huEq := ih ζ hζγ (hζγ.trans hγδ) u.val (hξEq ▸ hξuG)
        exact (mem_rankSlice_iff_exists_subset htr hzM).mpr ⟨ζ, hζγ, huEq ▸ hzu⟩
      · have hzM := (mem_rankSlice_iff.mp hz).2
        obtain ⟨ζ, hζγ, hzu⟩ := (mem_rankSlice_iff_exists_subset htr hzM).mp hz
        obtain ⟨u, hζu⟩ := ZFSet.mem_dom_iff.mp (hgDom.symm ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (hζγ.trans hγδ))
        have huM := pair_right_mem htr (htr.mem_of_mem g.property hζu)
        have huEq := ih ζ hζγ (hζγ.trans hγδ) u hζu
        exact (hstep ⟨z, hzM⟩).mpr
          ⟨⟨ζ.toZFSet, htr.mem_of_mem hγM (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζγ)⟩,
          ⟨u, huM⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζγ,
          ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hζu, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζγ⟩,
          huEq.symm ▸ hzu⟩
  have hα1M : (α + 1).toZFSet ∈ M := Ordinal.toZFSet_add_one α ▸ hrud.insert_mem hαM hαM
  have hStepEx : ∀ (β : Ordinal.{u}) (hβ : β < α + 1) (g : M),
      M.IsRecSeq Step ⟨β.toZFSet, hZF.stToZFSet_mm_ofle hβ.le hα1M⟩ g →
      ∃! v : M, Step ⟨β.toZFSet, hZF.stToZFSet_mm_ofle hβ.le hα1M⟩ g v := by
    intro β hβ g hg
    have hgDom : g.val.dom = β.toZFSet := hg.2.2.1
    have hvM : rankSlice M β ∈ M := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
      · simpa [rankSlice_zero] using hrud.empty_mem
      · obtain ⟨w, hw⟩ := ZFSet.mem_dom_iff.mp (hgDom.symm ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ γ))
        have hwM := pair_right_mem htr (htr.mem_of_mem g.property hw)
        have hwEq : w = rankSlice M γ := hsound (Order.succ γ) hβ.le g hg γ (Order.lt_succ γ) w hw
        have hEq : rankSlice M (Order.succ γ) = M.powersetIn w := by
          ext z; rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann, Order.lt_succ_iff,
            ← ZFSet.subset_vonNeumann, mem_powersetIn_iff, hwEq]
          exact ⟨fun ⟨hz, hzM⟩ ↦
              ⟨fun u hu ↦ mem_rankSlice_iff.mpr ⟨hz hu, htr.mem_of_mem hzM hu⟩, hzM⟩,
            fun ⟨hz, hzM⟩ ↦ ⟨fun u hu ↦ (mem_rankSlice_iff.mp (hz hu)).1, hzM⟩⟩
        exact hEq ▸ hZF.powersetIn_mem hwM
      · have hEq : rankSlice M β = g.val.ran.sUnion := by
          ext z; rw [mem_rankSlice_iff, ZFSet.mem_vonNeumann, hlim.lt_iff_nonempty_Ioo,
            ZFSet.mem_sUnion]
          refine ⟨fun ⟨⟨γ, hrz, hγβ⟩, hzM⟩ ↦ ?_, fun ⟨w, hwRan, hzw⟩ ↦ ?_⟩
          · obtain ⟨w, hγw⟩ := ZFSet.mem_dom_iff.mp (hgDom.symm ▸
              Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ)
            have hwEq := hsound β hβ.le g hg γ hγβ w hγw
            exact ⟨w, ZFSet.mem_ran_iff.mpr ⟨γ.toZFSet, hγw⟩,
              hwEq.symm ▸ mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hrz, hzM⟩⟩
          · obtain ⟨a, haw⟩ := ZFSet.mem_ran_iff.mp hwRan
            obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
              (hgDom ▸ ZFSet.mem_dom_iff.mpr ⟨w, haw⟩)
            rw [hsound β hβ.le g hg γ hγβ w haw, mem_rankSlice_iff, ZFSet.mem_vonNeumann] at hzw
            exact ⟨⟨γ, hzw.1, hγβ⟩, hzw.2⟩
        exact hEq ▸ hrud.sUnion_mem (hZF.ran_mem g.property)
    refine ⟨⟨rankSlice M β, hvM⟩, fun z ↦ ?_, fun v hv ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · rw [mem_rankSlice_iff_exists_subset htr z.property]
      refine ⟨fun ⟨γ, hγβ, hsub⟩ ↦ ?_, fun ⟨ξ, w, hξβ, hξw, hsub⟩ ↦ ?_⟩
      · obtain ⟨w, hγw⟩ := ZFSet.mem_dom_iff.mp (hgDom.symm ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ)
        have hwM := pair_right_mem htr (htr.mem_of_mem g.property hγw)
        exact ⟨⟨γ.toZFSet, hZF.stToZFSet_mm_ofle (hγβ.le.trans hβ.le) hα1M⟩, ⟨w, hwM⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ, hγw,
          (hsound β hβ.le g hg γ hγβ w hγw).symm ▸ hsub⟩
      · obtain ⟨γ, hγβ, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp hξβ
        exact ⟨γ, hγβ, hsound β hβ.le g hg γ hγβ w.val (hξEq ▸ hξw) ▸ hsub⟩
    · refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzM := htr.mem_of_mem v.property hz
        obtain ⟨ξ, w, hξβ, hξw, hsub⟩ := (hv ⟨z, hzM⟩).mp hz
        obtain ⟨γ, hγβ, hξEq⟩ := Ordinal.mem_toZFSet_iff.mp hξβ
        exact (mem_rankSlice_iff_exists_subset htr hzM).mpr
          ⟨γ, hγβ, hsound β hβ.le g hg γ hγβ w.val (hξEq ▸ hξw) ▸ hsub⟩
      · have hzM := (mem_rankSlice_iff.mp hz).2
        obtain ⟨γ, hγβ, hsub⟩ := (mem_rankSlice_iff_exists_subset htr hzM).mp hz
        obtain ⟨w, hγw⟩ := ZFSet.mem_dom_iff.mp (hgDom.symm ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ)
        exact (hv ⟨z, hzM⟩).mpr ⟨⟨γ.toZFSet, hZF.stToZFSet_mm_ofle (hγβ.le.trans hβ.le) hα1M⟩,
          ⟨w, pair_right_mem htr (htr.mem_of_mem g.property hγw)⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ, hγw,
          (hsound β hβ.le g hg γ hγβ w hγw).symm ▸ hsub⟩
  obtain ⟨F, hF, _⟩ := hZF.transfiniteRecursion hα1M hStepDef hStepEx
  have hFdom : F.val.dom = (α + 1).toZFSet := hF.2.2.1
  obtain ⟨w, hw⟩ := ZFSet.mem_dom_iff.mp (hFdom.symm ▸
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one α))
  exact hsound (α + 1) le_rfl F hF α (lt_add_one α) w hw ▸
    pair_right_mem htr (htr.mem_of_mem F.property hw)

/-- **Scott's-Trick Collection / Bounding Principle** in any transitive `ZF`-model class `M`:
for any `a ∈ M` and definable relation `P : M → M → Prop` total on `a`, there exists a bounding
set `B ∈ M` catching a witness `y ∈ B` for every `x ∈ a`. -/
theorem IsZFModel.collection (hZF : M.IsZFModel) {a : ZFSet.{u}} (ha : a ∈ M)
    {P : M → M → Prop} (hP : M.StDef 2 (fun xs ↦ P (xs 0) (xs 1)))
    (htot : ∀ x : M, x.val ∈ a → ∃ y : M, P x y) :
    ∃ B ∈ M, ∀ x : M, x.val ∈ a → ∃ y : M, y.val ∈ B ∧ P x y := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hdefR := isDef_isRank hZF
  let minRank : M → M → Prop := fun x α ↦
    α.val.IsOrdinal ∧ (∃ y : M, P x y ∧ α.val = y.val.rank.toZFSet) ∧
    ∀ β : M, β.val ∈ α.val → ¬ ∃ y : M, P x y ∧ β.val = y.val.rank.toZFSet
  have hdefMin : M.StDef 2 (fun xs ↦ minRank (xs 0) (xs 1)) :=
    StDef.congr (fun xs ↦ by
      simp only [minRank, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    ((isDef_isOrd htr).relabel ![1]).and <|
    (StDef.ex ((hP.relabel ![1, 0]).and (hdefR.relabel ![0, 2]))).and <|
    StDef.all ((StDef.of_mem 0 2).imp
      (StDef.ex ((hP.relabel ![2, 0]).and (hdefR.relabel ![0, 1]))).not)
  have huniq : ∀ x : M, x.val ∈ a → ∃! α : M, minRank x α := fun x hx ↦ by
    let S : Set Ordinal.{u} := {β : Ordinal.{u} | ∃ y : M, P x y ∧ y.val.rank = β}
    have hSne : S.Nonempty := let ⟨y, hy⟩ := htot x hx; ⟨y.val.rank, y, hy, rfl⟩
    let α₀ : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
    obtain ⟨y₀, hy₀P, hy₀R⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
    have hy₀R' : y₀.val.rank = α₀ := hy₀R
    have hα₀M : α₀.toZFSet ∈ M := by rw [← hy₀R']; exact hZF.stRk_toZFSet_mem y₀.property
    refine ⟨⟨α₀.toZFSet, hα₀M⟩, ⟨ZFSet.isOrdinal_toZFSet α₀, ⟨y₀, hy₀P, by rw [hy₀R']⟩,
      fun β hβα ⟨y, hyP, hβR⟩ ↦ ?_⟩, fun α' ⟨hα'Ord, ⟨y', hy'P, hα'R⟩, hmin'⟩ ↦ Subtype.ext ?_⟩
    · obtain ⟨γ, hγα, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβα
      exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
        ⟨y, hyP, Ordinal.toZFSet_injective (hβR.symm.trans hβEq.symm)⟩ hγα
    · have hle1 : α₀ ≤ α'.val.rank := not_lt.mp fun hlt ↦
        WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨y', hy'P, Ordinal.toZFSet_injective (hα'R.symm.trans hα'Ord.toZFSet_rank_eq.symm)⟩ hlt
      have hle2 : α'.val.rank ≤ α₀ := not_lt.mp fun hlt ↦
        hmin' ⟨α₀.toZFSet, hα₀M⟩
          (hα'Ord.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
          ⟨y₀, hy₀P, by rw [hy₀R']⟩
      rw [← hα'Ord.toZFSet_rank_eq, le_antisymm hle2 hle1]
  obtain ⟨S, hSM, hS⟩ := hdefMin.replacement hZF.satisfiesReplacement ha huniq
  have hSOrd : S.sUnion.IsOrdinal := by
    refine ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr ⟨fun {y} hy {z} hz ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨α, hαS, hyα⟩ := ZFSet.mem_sUnion.mp hy
      obtain ⟨_, _, _, hαOrd, _⟩ := (hS α).mp hαS
      exact ZFSet.mem_sUnion.mpr ⟨α, hαS, hαOrd.isTransitive.mem_trans hz hyα⟩
    · obtain ⟨α, hαS, huα⟩ := ZFSet.mem_sUnion.mp hu
      obtain ⟨_, _, _, hαOrd, _⟩ := (hS α).mp hαS
      exact (hαOrd.mem huα).isTransitive
  let δ : Ordinal.{u} := S.sUnion.rank + 1
  have hδM : δ.toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one, hSOrd.toZFSet_rank_eq]
    exact hrud.insert_mem (hrud.sUnion_mem hSM) (hrud.sUnion_mem hSM)
  refine ⟨rankSlice M δ, hZF.stRnkSlic_mem hδM, fun x hx ↦ ?_⟩
  obtain ⟨α, ⟨hαOrd, ⟨y, hyP, hαR⟩, hmin⟩, _⟩ := huniq x hx
  have hαS : α.val ∈ S := (hS α.val).mpr ⟨α.property, x, hx, hαOrd, ⟨y, hyP, hαR⟩, hmin⟩
  have hαle : α.val.rank ≤ S.sUnion.rank := by
    refine le_of_forall_lt fun γ hγ ↦ ?_
    have hγmem : γ.toZFSet ∈ S.sUnion := ZFSet.mem_sUnion.mpr
      ⟨α.val, hαS, hαOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ⟩
    rw [← Ordinal.rank_toZFSet γ]
    exact ZFSet.rank_lt_of_mem hγmem
  have hyLt : y.val.rank < δ := by
    have hrEq : y.val.rank = α.val.rank := by
      rw [← Ordinal.rank_toZFSet y.val.rank, ← hαR]
    exact (hrEq ▸ hαle).trans_lt (lt_add_one _)
  exact ⟨y, mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hyLt, y.property⟩, hyP⟩

/-- Internal check-name witness predicate: `T` is transitive and `f` assigns to every `u ∈ T` the
check name `checkName one u = {pair (f(v)) one | v ∈ u}`. -/
def IsCheckWitness (M : ZFClass.{u}) (one T f : M) : Prop :=
  T.val.IsTransitive ∧ ZFSet.IsPartialFunc f.val ∧ f.val.dom = T.val ∧
  ∀ u : M, u.val ∈ T.val → ∀ c : M, ZFSet.pair u.val c.val ∈ f.val →
    ∀ z : M, z.val ∈ c.val ↔ ∃ v : M, v.val ∈ u.val ∧ ∃ cv : M,
      ZFSet.pair v.val cv.val ∈ f.val ∧ z.val = ZFSet.pair cv.val one.val

theorem isCheckWitness_def (M : ZFClass.{u}) (one T f : M) :
    M.IsCheckWitness one T f =
      (T.val.IsTransitive ∧ ZFSet.IsPartialFunc f.val ∧ f.val.dom = T.val ∧
        ∀ u : M, u.val ∈ T.val → ∀ c : M, ZFSet.pair u.val c.val ∈ f.val →
          ∀ z : M, z.val ∈ c.val ↔ ∃ v : M, v.val ∈ u.val ∧ ∃ cv : M,
            ZFSet.pair v.val cv.val ∈ f.val ∧ z.val = ZFSet.pair cv.val one.val) := rfl

theorem isDef_isCheckWitness (hM : M.IsTransitiveClass) :
    M.StDef 3 (fun xs ↦ M.IsCheckWitness (xs 0) (xs 1) (xs 2)) :=
  StDef.congr (fun xs ↦ by
    simp only [IsCheckWitness, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr eq_comm Iff.rfl) <|
  ((isDef_isTransitive hM).relabel ![1]).and <|
  ((isDef_isPartialFunc hM).relabel ![2]).and <|
  ((isDef_isDom hM).relabel ![2, 1]).and <|
  StDef.all ((StDef.of_mem 0 2).imp (StDef.all (((isDef_pairMem hM).relabel ![1, 0, 4]).imp <|
    StDef.all ((StDef.of_mem 0 1).iff (StDef.ex ((StDef.of_mem 0 3).and
      (StDef.ex (((isDef_pairMem hM).relabel ![1, 0, 7]).and
        ((isDef_isPair hM).relabel ![0, 5, 2])))))))))

/-- Unfolding characterization of membership in `ZFSet.checkName one x`. -/
@[simp, nolint simpNF]
theorem stM_checkName_iff {one x z : ZFSet.{u}} :
    z ∈ ZFSet.checkName one x ↔ ∃ y ∈ x, z = ZFSet.pair (ZFSet.checkName one y) one := by
  have hfix : ZFSet.checkName one x =
      ZFSet.iUnion fun y : x ↦ {ZFSet.pair (ZFSet.checkName one y.val) one} :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u})))
      (fun x ih ↦ ZFSet.iUnion fun y : x ↦ {ZFSet.pair (ih y.val
          (ZFSet.rank_lt_of_mem y.property)) one}) x
  rw [hfix, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, ZFSet.mem_singleton.mp hz⟩,
    fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, ZFSet.mem_singleton.mpr hz⟩⟩

private lemma isCheckWitness_sound (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    {one T f : M} (hw : M.IsCheckWitness one T f) :
    ∀ u ∈ T.val, ∀ c, ZFSet.pair u c ∈ f.val → c = ZFSet.checkName one.val u := by
  intro u
  induction u using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h u ih =>
    intro huT c hp
    have huM := hM.mem_of_mem T.property huT
    have hcM := pair_right_mem hM (hM.mem_of_mem f.property hp)
    have hiff := hw.2.2.2 ⟨u, huM⟩ huT ⟨c, hcM⟩ hp
    ext z
    rw [stM_checkName_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨v, hvu, hEq⟩ ↦ ?_⟩
    · obtain ⟨v, hvu, cv, hvcv, hzEq⟩ := (hiff ⟨z, hM.mem_of_mem hcM hz⟩).mp hz
      have hcvEq := ih v.val (ZFSet.rank_lt_of_mem hvu) (hw.1.mem_trans hvu huT) cv.val hvcv
      exact ⟨v.val, hvu, hzEq.trans (by rw [hcvEq])⟩
    · have hvT := hw.1.mem_trans hvu huT
      obtain ⟨cv, hvcv⟩ := ZFSet.mem_dom_iff.mp (hw.2.2.1.symm ▸ hvT)
      have hcvM := pair_right_mem hM (hM.mem_of_mem f.property hvcv)
      have hcvEq := ih v (ZFSet.rank_lt_of_mem hvu) hvT cv hvcv
      have hzM : z ∈ M := hEq ▸ hcvEq ▸ hrud.pair_mem hcvM one.property
      exact (hiff ⟨z, hzM⟩).mpr ⟨⟨v, hM.mem_of_mem huM hvu⟩, hvu, ⟨cv, hcvM⟩, hvcv,
        by dsimp only; rw [hEq, hcvEq]⟩

private lemma exists_isCheckWitness (hZF : M.IsZFModel) {one : ZFSet.{u}} (honeM : one ∈ M)
    (z : ZFSet.{u}) (hzM : z ∈ M) :
    ∃ T f : M, M.IsCheckWitness ⟨one, honeM⟩ T f ∧ z ∈ T.val := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  induction z using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h z ih =>
    let tc := z.transitiveClosure
    have htcM : tc ∈ M := hZF.stTransitiveClsre_mem hzM
    have hdefP : M.StDef 2 (fun xs ↦ ∃ c T f : M, M.IsCheckWitness ⟨one, honeM⟩ T f ∧
        (xs 0).val ∈ T.val ∧ ZFSet.pair (xs 0).val c.val ∈ f.val ∧
            (xs 1).val = ZFSet.pair (xs 0).val c.val) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex
        ((((isDef_isCheckWitness htr).fix ⟨one, honeM⟩).relabel ![1, 0]).and
        ((StDef.of_mem 3 1).and (((isDef_pairMem htr).relabel ![3, 2, 0]).and
          ((isDef_isPair htr).relabel ![3, 2, 4]))))))
    have huniq : ∀ u : M, u.val ∈ tc → ∃! p : M, ∃ c T f : M, M.IsCheckWitness ⟨one, honeM⟩ T f ∧
        u.val ∈ T.val ∧ ZFSet.pair u.val c.val ∈ f.val ∧ p.val = ZFSet.pair u.val c.val :=
            fun u hu ↦ by
      have hlt : u.val.rank < z.rank := by
        rw [← ZFSet.rank_transitiveClosure z]; exact ZFSet.rank_lt_of_mem hu
      obtain ⟨T, f, hTf, huT⟩ := ih u.val hlt u.property
      obtain ⟨c, huc⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ huT)
      have hcM := pair_right_mem htr (htr.mem_of_mem f.property huc)
      refine ⟨⟨_, hrud.pair_mem u.property hcM⟩, ⟨⟨c, hcM⟩, T, f, hTf, huT, huc, rfl⟩,
        fun p ⟨c', T', f', hTf', huT', huc', hp⟩ ↦ Subtype.ext ?_⟩
      dsimp only
      rw [hp, isCheckWitness_sound htr hrud hTf' u.val huT' c'.val huc',
        isCheckWitness_sound htr hrud hTf u.val huT c huc]
    obtain ⟨f₀, hf₀M, hf₀⟩ := hdefP.replacement hZF.satisfiesReplacement htcM huniq
    have hf₀_iff : ∀ p, p ∈ f₀ ↔ ∃ u ∈ tc, p = ZFSet.pair u (ZFSet.checkName one u) := fun p ↦ by
      rw [hf₀]
      refine ⟨fun ⟨_, u, hu, c, T, f, hTf, huT, huc, hp⟩ ↦
        ⟨u.val, hu, hp.trans (by rw [isCheckWitness_sound htr hrud hTf u.val huT c.val huc])⟩,
        fun ⟨u, hu, hp⟩ ↦ ?_⟩
      have huM := htr.mem_of_mem htcM hu
      have hlt : u.rank < z.rank := by
        rw [← ZFSet.rank_transitiveClosure z]; exact ZFSet.rank_lt_of_mem hu
      obtain ⟨T, f, hTf, huT⟩ := ih u hlt huM
      obtain ⟨c, huc⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ huT)
      have hcM := pair_right_mem htr (htr.mem_of_mem f.property huc)
      have hcEq := isCheckWitness_sound htr hrud hTf u huT c huc
      exact ⟨hp ▸ hrud.pair_mem huM (hcEq ▸ hcM), ⟨u, huM⟩, hu, ⟨c, hcM⟩, T, f, hTf, huT, huc,
        hp.trans (by dsimp only; rw [hcEq])⟩
    have hdefPair : M.StDef 2 (fun xs ↦ ∃ c : M, ZFSet.pair (xs 0).val c.val ∈ f₀ ∧
        (xs 1).val = ZFSet.pair c.val one) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex ((stDef_pairMem_const htr ⟨f₀, hf₀M⟩ 1 0).and
        ((((isDef_isPair htr).relabel ![1, 0, 2]).fix ⟨one, honeM⟩).relabel ![0, 2]))
    have huniqC : ∀ y : M, y.val ∈ z → ∃! w : M, ∃ c : M,
        ZFSet.pair y.val c.val ∈ f₀ ∧ w.val = ZFSet.pair c.val one := fun y hy ↦ by
      have hp := (hf₀_iff _).mpr ⟨y.val, ZFSet.mem_transitiveClosure_of_mem hy, rfl⟩
      have hcM := pair_right_mem htr (htr.mem_of_mem hf₀M hp)
      refine ⟨⟨_, hrud.pair_mem hcM honeM⟩, ⟨⟨_, hcM⟩, hp, rfl⟩,
        fun w ⟨c, hcp, hw⟩ ↦ Subtype.ext ?_⟩
      obtain ⟨u, _, hEq⟩ := (hf₀_iff _).mp hcp
      obtain ⟨rfl, hcEq⟩ := ZFSet.pair_injective hEq
      rw [hw, hcEq]
    obtain ⟨cz, hczM, hcz⟩ := hdefPair.replacement hZF.satisfiesReplacement hzM huniqC
    have hczEq : cz = ZFSet.checkName one z := by
      ext w
      rw [hcz, stM_checkName_iff]
      refine ⟨fun ⟨_, y, hyz, c, hcp, hw⟩ ↦ ?_, fun ⟨y, hyz, hw⟩ ↦ ?_⟩
      · obtain ⟨u, _, hEq⟩ := (hf₀_iff _).mp hcp
        obtain ⟨rfl, hcEq⟩ := ZFSet.pair_injective hEq
        exact ⟨y.val, hyz, hw.trans (by rw [hcEq])⟩
      · have hp := (hf₀_iff _).mpr ⟨y, ZFSet.mem_transitiveClosure_of_mem hyz, rfl⟩
        have hcM := pair_right_mem htr (htr.mem_of_mem hf₀M hp)
        exact ⟨hw ▸ hrud.pair_mem hcM honeM, ⟨y, htr.mem_of_mem hzM hyz⟩, hyz, ⟨_, hcM⟩, hp, hw⟩
    have hzNotTc : z ∉ tc := fun h ↦
      (lt_irrefl z.rank) (by simpa [tc, ZFSet.rank_transitiveClosure] using ZFSet.rank_lt_of_mem h)
    have hf₀P : ZFSet.IsPartialFunc f₀ :=
      ⟨fun p hp ↦ let ⟨u, _, hEq⟩ := (hf₀_iff p).mp hp; ⟨u, ZFSet.checkName one u, hEq⟩,
       fun a b₁ b₂ h1 h2 ↦ by
         obtain ⟨u₁, _, e1⟩ := (hf₀_iff _).mp h1; obtain ⟨u₂, _, e2⟩ := (hf₀_iff _).mp h2
         obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e1; obtain ⟨hEq, rfl⟩ := ZFSet.pair_injective e2
         rw [hEq]⟩
    have hf₀Dom : f₀.dom = tc := by
      ext u; rw [ZFSet.mem_dom_iff]
      exact ⟨fun ⟨b, hb⟩ ↦ let ⟨u', hu', e⟩ := (hf₀_iff _).mp hb; (ZFSet.pair_injective e).1 ▸ hu',
        fun hu ↦ ⟨ZFSet.checkName one u, (hf₀_iff _).mpr ⟨u, hu, rfl⟩⟩⟩
    let T : ZFSet.{u} := insert z tc
    let f : ZFSet.{u} := insert (ZFSet.pair z cz) f₀
    refine ⟨⟨T, hrud.insert_mem hzM htcM⟩, ⟨f, hrud.insert_mem (hrud.pair_mem hzM hczM) hf₀M⟩,
      ⟨?_, hf₀P.insert_mem_iff (hf₀Dom.symm ▸ hzNotTc), ?_, fun u huT c hpair w ↦ ?_⟩,
      ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    · intro y hy v hv
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hytc
      · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_transitiveClosure_of_mem hv)
      · exact ZFSet.mem_insert_of_mem _ ((ZFSet.isTransitive_transitiveClosure z).mem_trans hv hytc)
    · ext a; simp only [T, f, ZFSet.mem_dom_iff, ZFSet.mem_insert_iff]
      refine ⟨fun ⟨b, h⟩ ↦ h.elim (fun e ↦ .inl (ZFSet.pair_injective e).1)
          (fun hb ↦ .inr (hf₀Dom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hb⟩)),
        fun h ↦ h.elim (fun e ↦ ⟨_, .inl (by rw [e])⟩)
          (fun ha ↦ ⟨ZFSet.checkName one a, .inr ((hf₀_iff _).mpr ⟨a, ha, rfl⟩)⟩)⟩
    · have hcEq : c.val = ZFSet.checkName one u.val := by
        rcases ZFSet.mem_insert_iff.mp hpair with hEq | hp0
        · obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2, hczEq]
        · obtain ⟨u', _, hEq⟩ := (hf₀_iff _).mp hp0
          obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2]
      rw [hcEq, stM_checkName_iff]
      refine ⟨fun ⟨v, hvu, hwEq⟩ ↦ ?_, fun ⟨v, hvu, cv, hvcv, hwEq⟩ ↦ ?_⟩
      · have hvtc : v ∈ tc := by
          rcases ZFSet.mem_insert_iff.mp huT with rfl | hutc
          · exact ZFSet.mem_transitiveClosure_of_mem hvu
          · exact (ZFSet.isTransitive_transitiveClosure z).mem_trans hvu hutc
        have hvp : ZFSet.pair v (ZFSet.checkName one v) ∈ f :=
          ZFSet.mem_insert_of_mem _ ((hf₀_iff _).mpr ⟨v, hvtc, rfl⟩)
        have hcvM := pair_right_mem htr
          (htr.mem_of_mem (hrud.insert_mem (hrud.pair_mem hzM hczM) hf₀M) hvp)
        exact ⟨⟨v, htr.mem_of_mem u.property hvu⟩, hvu, ⟨_, hcvM⟩, hvp, hwEq⟩
      · have hcvEq : cv.val = ZFSet.checkName one v.val := by
          rcases ZFSet.mem_insert_iff.mp hvcv with hEq | hp0
          · obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2, hczEq]
          · obtain ⟨v', _, hEq⟩ := (hf₀_iff _).mp hp0
            obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2]
        exact ⟨v.val, hvu, hwEq.trans (by rw [hcvEq])⟩

/-- Every ground-model set `x ∈ M` has its canonical check name `checkName one x ∈ M`. -/
theorem IsZFModel.stChckNam_mem (hZF : M.IsZFModel) {one x : ZFSet.{u}}
    (honeM : one ∈ M) (hx : x ∈ M) : ZFSet.checkName one x ∈ M := by
  obtain ⟨T, f, hTf, hxT⟩ := exists_isCheckWitness hZF honeM x hx
  obtain ⟨c, hpair⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ hxT)
  exact isCheckWitness_sound hZF.isTransitiveClass hZF.isRudimentaryClosed hTf x hxT c hpair ▸
    pair_right_mem hZF.isTransitiveClass (hZF.isTransitiveClass.mem_of_mem f.property hpair)

/-- The canonical check-name function `y = checkName one x` is first-order definable over any
transitive `ZF`-model class `M`. -/
theorem isDef_isCheckName (hZF : M.IsZFModel) :
    M.StDef 3 (fun xs ↦ (xs 2).val = ZFSet.checkName (xs 0).val (xs 1).val) := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  refine StDef.congr (fun xs ↦ ?_) <|
    StDef.ex (StDef.ex (((isDef_isCheckWitness htr).relabel ![2, 1, 0]).and
      ((StDef.of_mem 3 1).and ((isDef_pairMem htr).relabel ![3, 4, 0]))))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun h ↦ ?_, fun ⟨T, f, hTf, hxT, hp⟩ ↦ isCheckWitness_sound htr hrud hTf _ hxT _ hp⟩
  obtain ⟨T, f, hTf, hxT⟩ := exists_isCheckWitness hZF (xs 0).property (xs 1).val (xs 1).property
  obtain ⟨c, hp⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ hxT)
  have hcEq := isCheckWitness_sound htr hrud hTf _ hxT c hp
  exact ⟨T, f, hTf, hxT, (h.trans hcEq.symm) ▸ hp⟩

end ZFModelRecursion

end ZFClass

