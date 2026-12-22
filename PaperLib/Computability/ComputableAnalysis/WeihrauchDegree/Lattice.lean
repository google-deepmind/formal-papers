module

public import PaperLib.Computability.ComputableAnalysis.WeihrauchDegree.Basic

/-!
# Join-Semilattice of Weihrauch Degrees and Parallelization Closure

This module builds the binary coproduct, countable parallelization, Baire reflection,
join-semilattice of computable Weihrauch degrees, parallelization closure operator, and strict
separation witnesses on top of `PaperLib.Computability.ComputableAnalysis.WeihrauchDegree.Basic`:

- Binary coproduct `Problem.coprod` (`strongWeihrauchReducible_coprod_left`,
  `strongWeihrauchReducible_coprod_right`, `coprod_weihrauchReducible_iff`) and countable
  parallelization `Problem.infParallel` (`strongWeihrauchReducible_parallelize`,
  `WeihrauchReducible.parallelize`, `StrongWeihrauchReducible.parallelize`,
  `parallelize_parallelize_strongWeihrauchEquiv`).
- Canonical Baire reflection `Weihrauch.Problem.toBaire`, the quotient join-semilattice
  `WeihrauchDegree`, `Weihrauch.Problem.degree`, `parallelizeClosure : ClosureOperator
  WeihrauchDegree`, and strict separation witnesses (`exists_weihrauchStrictLt_baire`,
  `Nontrivial WeihrauchDegree`).

## Main declarations

- `Computability.coprod_weihrauchReducible_iff`,
  `Computability.strongWeihrauchReducible_parallelize`,
  `Computability.WeihrauchReducible.parallelize`,
  `Computability.StrongWeihrauchReducible.parallelize`,
  `Computability.parallelize_parallelize_strongWeihrauchEquiv`.
- `Weihrauch.Problem.toBaire`, `Computability.computableWeihrauchPreorder`,
  `Computability.WeihrauchDegree`, `Weihrauch.Problem.degree`,
  `Weihrauch.Problem.degree_coprod`, `Computability.parallelizeClosure`,
  `Computability.parallelizeClosure_degree`, `Computability.exists_weihrauchStrictLt_baire`,
  `Computability.instNontrivialWeihrauchDegree`.
-/

@[expose] public section

/-! ### Private Type-2 stream combinators -/

namespace Computability

open Weihrauch

section PrivateCombinators

private def branchZeroOp (F₀ F₁ : (ℕ → ℕ) →. (ℕ → ℕ)) : (ℕ → ℕ) →. (ℕ → ℕ) :=
  fun p ↦ if p 0 = 0 then F₀ p else if p 0 = 1 then F₁ p else Part.none

private theorem isType2Computable_branchZeroOp {F₀ F₁ : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₀ : IsType2Computable F₀) (h₁ : IsType2Computable F₁) :
    IsType2Computable (branchZeroOp F₀ F₁) := by
  obtain ⟨φ₀, hc₀, hφ₀, rfl⟩ := isType2Computable_iff.mp h₀
  obtain ⟨φ₁, hc₁, hφ₁, rfl⟩ := isType2Computable_iff.mp h₁
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    bif decide (w.head? = some 0) then (φ₀ w)[k]?
    else bif decide (w.head? = some 1) then (φ₁ w)[k]? else none
  have hb0 : Primrec fun w : List ℕ ↦ decide (w.head? = some 0) :=
    (Primrec.eq.comp Primrec.list_head? (Primrec.const (some 0))).decide
  have hb1 : Primrec fun w : List ℕ ↦ decide (w.head? = some 1) :=
    (Primrec.eq.comp Primrec.list_head? (Primrec.const (some 1))).decide
  have hcomp : Computable₂ step :=
    (Computable.cond (hb0.to_comp.comp Computable.fst)
      (Computable.list_getElem?.comp (hc₀.comp Computable.fst) Computable.snd)
      (Computable.cond (hb1.to_comp.comp Computable.fst)
        (Computable.list_getElem?.comp (hc₁.comp Computable.fst) Computable.snd)
        (Computable.const none))).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨c, v⟩
    · simp [step] at hb
    · simp [step] at hb
    · rcases huv with ⟨t, ht⟩; simp at ht
    · obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp huv
      rcases a with _ | _ | a
      · simp only [step, List.head?_cons, decide_true, Bool.cond_true] at hb ⊢
        exact hφ₀.getElem?_eq_some huv hb
      · have hne : (some 1 : Option ℕ) ≠ some 0 := by decide
        simp only [step, List.head?_cons, hne, decide_false, decide_true,
          Bool.cond_false, Bool.cond_true] at hb ⊢
        exact hφ₁.getElem?_eq_some huv hb
      · simp [step] at hb
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  have hhead_succ : ∀ n : ℕ, (prefixWord p (n + 1)).head? = some (p 0) := fun n ↦ by
    rw [prefixWord_def, List.ofFn_succ]; rfl
  have hbranch : ∀ (φ : List ℕ → List ℕ), IsPrefixMonotone φ →
      (∀ n, step (prefixWord p (n + 1)) = fun k ↦ (φ (prefixWord p (n + 1)))[k]?) →
      (q ∈ evalWordMachine φ p ↔ ∀ k : ℕ, ∃ n : ℕ, step (prefixWord p n) k = some (q k)) := by
    intro φ hφ hstep_succ; rw [hφ.mem_evalWordMachine_iff_exists_getElem?]
    refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
    · obtain ⟨n, hn⟩ := hall k
      have hn' := hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (Nat.le_succ n)) hn
      exact ⟨n + 1, by rwa [hstep_succ n]⟩
    · obtain ⟨n, hn⟩ := hall k
      cases n with
      | zero => simp [step] at hn
      | succ n => exact ⟨n + 1, by rwa [hstep_succ n] at hn⟩
  dsimp only [branchZeroOp]
  split_ifs with hp0 hp1
  · exact hbranch φ₀ hφ₀ fun n ↦ funext fun k ↦ by simp [step, hhead_succ, hp0]
  · exact hbranch φ₁ hφ₁ fun n ↦ funext fun k ↦ by simp [step, hhead_succ, hp1]
  · simp only [Part.notMem_none, false_iff]
    intro hall; obtain ⟨n, hn⟩ := hall 0
    cases n with
    | zero => simp [step] at hn
    | succ n => simp [step, hhead_succ, hp0, hp1] at hn

private def coordPrefix (w : List ℕ) (k : ℕ) : List ℕ :=
  wordMachineOfStep (fun u j ↦ u[Nat.pair k j]?) w

private theorem primrec_coordPrefix : Primrec₂ coordPrefix := by
  let step : List (Option ℕ) → ℕ → Option ℕ := fun os j ↦ (os[j]?).bind id
  have hstep : Primrec₂ step := Primrec.option_bind Primrec.list_getElem? Primrec.snd.to₂
  have hmap : Primrec fun wk : List ℕ × ℕ ↦
      (List.range wk.1.length).map fun j ↦ wk.1[Nat.pair wk.2 j]? :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  refine ((primrec_wordMachineOfStep hstep).comp hmap).to₂.of_eq fun w k ↦ ?_
  rw [coordPrefix, wordMachineOfStep_def, wordMachineOfStep_def]
  have hidx : ((List.range ((List.range w.length).map fun j ↦ w[Nat.pair k j]?).length).findIdx
        fun j ↦ !(step ((List.range w.length).map fun j ↦ w[Nat.pair k j]?) j).isSome) =
      (List.range w.length).findIdx fun j ↦ !(w[Nat.pair k j]?).isSome := by
    rw [List.length_map, List.length_range]
    exact le_antisymm
      (List.findIdx_le_findIdx fun j hj ↦ by rw [List.mem_range] at hj; simp [step, hj])
      (List.findIdx_le_findIdx fun j hj ↦ by rw [List.mem_range] at hj; simp [step, hj])
  rw [hidx]
  refine List.filterMap_congr rfl fun j hj ↦ ?_
  rw [List.mem_range] at hj
  have hlt : j < w.length := lt_of_lt_of_le hj
    ((List.findIdx_le_length (xs := List.range w.length)).trans_eq List.length_range)
  simp [step, hlt]

private theorem exists_parallelizeStreamOp {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F) :
    ∃ G : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable G ∧
      ∀ p q : ℕ → ℕ, q ∈ G p ↔ ∀ k : ℕ, untupleStream q k ∈ F (untupleStream p k) := by
  obtain ⟨φ, hcφ, hφ, rfl⟩ := isType2Computable_iff.mp hF
  have hcons_cp : ∀ k : ℕ, IsPrefixConsistent (fun (u : List ℕ) (j : ℕ) ↦ u[Nat.pair k j]?) :=
    fun k ↦ isPrefixConsistent_getElem?_comp (Nat.pair k)
  have hmono_cp : ∀ k : ℕ, IsPrefixMonotone (fun w ↦ coordPrefix w k) :=
    fun k ↦ (hcons_cp k).isPrefixMonotone_wordMachineOfStep
  have heval_cp : ∀ (p : ℕ → ℕ) (k : ℕ),
      untupleStream p k ∈ evalWordMachine (fun w ↦ coordPrefix w k) p := fun p k ↦
    (hcons_cp k).mem_evalWordMachine_wordMachineOfStep_iff.mpr fun j ↦
      ⟨Nat.pair k j + 1, by
        have hlt : Nat.pair k j < (prefixWord p (Nat.pair k j + 1)).length := by simp
        rw [List.getElem?_eq_getElem hlt, getElem_prefixWord, untupleStream_apply]⟩
  let step : List ℕ → ℕ → Option ℕ := fun w idx ↦ (φ (coordPrefix w idx.unpair.1))[idx.unpair.2]?
  have hcomp : Computable₂ step :=
    (Computable.list_getElem?.comp
      (hcφ.comp (primrec_coordPrefix.to_comp.comp Computable.fst
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun _ _ huv idx _ hb ↦
    (hφ.comp (hmono_cp idx.unpair.1)).getElem?_eq_some huv hb
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp,
      hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun p q ↦ ?_⟩
  rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]
  refine ⟨fun hall k ↦ ?_, fun hall idx ↦ ?_⟩
  · have hcomp_k := (hmono_cp k).evalWordMachine_comp hφ
    have hmem_comp : untupleStream q k ∈ evalWordMachine (φ ∘ fun w ↦ coordPrefix w k) p := by
      rw [(hφ.comp (hmono_cp k)).mem_evalWordMachine_iff_exists_getElem?]
      intro m; obtain ⟨N, hN⟩ := hall (Nat.pair k m)
      exact ⟨N, by simpa [step, Function.comp_apply] using hN⟩
    rw [hcomp_k, Part.mem_bind_iff] at hmem_comp
    obtain ⟨r, hr, hqr⟩ := hmem_comp
    exact Part.mem_unique hr (heval_cp p k) ▸ hqr
  · have hcomp_k := (hmono_cp idx.unpair.1).evalWordMachine_comp hφ
    have hmem_comp : untupleStream q idx.unpair.1 ∈
        evalWordMachine (φ ∘ fun w ↦ coordPrefix w idx.unpair.1) p := by
      rw [hcomp_k, Part.mem_bind_iff]
      exact ⟨untupleStream p idx.unpair.1, heval_cp p idx.unpair.1, hall idx.unpair.1⟩
    obtain ⟨N, hN⟩ := (hφ.comp (hmono_cp idx.unpair.1)).mem_evalWordMachine_iff_exists_getElem?.mp
      hmem_comp idx.unpair.2
    exact ⟨N, by simpa [step, Function.comp_apply, untupleStream_apply] using hN⟩

private theorem isType2Computable_zipTuple :
    IsType2Computable (fun p : ℕ → ℕ ↦
      Part.some (tupleStream fun k ↦ pairStream (untupleStream (fstStream p) k)
        (untupleStream (sndStream p) k))) := by
  let idxFn : ℕ → ℕ := fun idx ↦
    bif idx.unpair.2.bodd then 2 * Nat.pair idx.unpair.1 idx.unpair.2.div2 + 1
    else 2 * Nat.pair idx.unpair.1 idx.unpair.2.div2
  have heven : Computable fun idx : ℕ ↦ 2 * Nat.pair idx.unpair.1 (idx.unpair.2).div2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.unpair)
        (Computable.nat_div2.comp (Computable.snd.comp Computable.unpair)))
  have hpre := isType2Computable_precomp
    (Computable.cond (Computable.nat_bodd.comp (Computable.snd.comp Computable.unpair))
      (Computable.succ.comp heven) heven)
  have heq : (fun p : ℕ → ℕ ↦ Part.some fun idx ↦ p (idxFn idx)) =
      fun p : ℕ → ℕ ↦ Part.some (tupleStream fun k ↦
        pairStream (untupleStream (fstStream p) k) (untupleStream (sndStream p) k)) := by
    ext p q; simp only [Part.mem_some_iff]
    refine ⟨fun h ↦ h.trans (funext fun idx ↦ ?_), fun h ↦ h.trans (funext fun idx ↦ ?_)⟩ <;>
      (cases hb : idx.unpair.2.bodd <;> simp [idxFn, pairStream_apply, hb])
  rwa [heq] at hpre

private theorem isType2Computable_transposeAssocLeft :
    IsType2Computable (fun p : ℕ → ℕ ↦
      Part.some fun idx ↦ p (Nat.pair idx.unpair.1.unpair.1
        (Nat.pair idx.unpair.1.unpair.2 idx.unpair.2))) := by
  have hu : Computable fun idx : ℕ ↦ idx.unpair.1 := Computable.fst.comp Computable.unpair
  exact isType2Computable_precomp
    (Primrec₂.natPair.to_comp.comp (Computable.fst.comp (Computable.unpair.comp hu))
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp (Computable.unpair.comp hu))
        (Computable.snd.comp Computable.unpair)))

private theorem isType2Computable_transposeAssocRight :
    IsType2Computable (fun p : ℕ → ℕ ↦
      Part.some fun idx ↦ p (Nat.pair (Nat.pair idx.unpair.1 idx.unpair.2.unpair.1)
        idx.unpair.2.unpair.2)) := by
  have hv : Computable fun idx : ℕ ↦ idx.unpair.2 := Computable.snd.comp Computable.unpair
  exact isType2Computable_precomp
    (Primrec₂.natPair.to_comp.comp
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.unpair)
        (Computable.fst.comp (Computable.unpair.comp hv)))
      (Computable.snd.comp (Computable.unpair.comp hv)))

end PrivateCombinators

/-! ### Coproduct and countable parallelization of problems -/

section LatticeOperations

/-- Left injection into the coproduct problem: $f \le_{\mathrm{sW}} f \sqcup g$. -/
theorem strongWeihrauchReducible_coprod_left {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : StrongWeihrauchReducible f (f.coprod g) := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (prependTag 0 p), requireTag 0,
      isType2Computable_prependTag 0, isType2Computable_requireTag 0, fun p x hxp hne ↦ ?_⟩
  refine ⟨prependTag 0 p, Part.mem_some _, Sum.inl x, by simp [hxp], hne.image Sum.inl,
    fun r yv hyvr hyv_rel ↦ ?_⟩
  obtain ⟨y, hyx, rfl⟩ := hyv_rel
  have hyr : r 0 = 0 ∧ y ∈ f.ρY (tailStream r) := by
    simpa [← tailStream_eq_tailSeq] using hyvr
  exact ⟨tailStream r, by simp [hyr.1], y, hyr.2, hyx⟩

/-- Right injection into the coproduct problem: $g \le_{\mathrm{sW}} f \sqcup g$. -/
theorem strongWeihrauchReducible_coprod_right {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : StrongWeihrauchReducible g (f.coprod g) := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (prependTag 1 p), requireTag 1,
      isType2Computable_prependTag 1, isType2Computable_requireTag 1, fun p u hup hne ↦ ?_⟩
  refine ⟨prependTag 1 p, Part.mem_some _, Sum.inr u, by simp [hup], hne.image Sum.inr,
    fun r yv hyvr hyv_rel ↦ ?_⟩
  obtain ⟨v, hvu, rfl⟩ := hyv_rel
  have hvr : r 0 = 1 ∧ v ∈ g.ρY (tailStream r) := by
    simpa [← tailStream_eq_tailSeq] using hyvr
  exact ⟨tailStream r, by simp [hvr.1], v, hvr.2, hvu⟩

/-- Left Weihrauch upper bound for coproduct: $f \le_{\mathrm{W}} f \sqcup g$. -/
theorem weihrauchReducible_coprod_left {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : WeihrauchReducible f (f.coprod g) :=
  (strongWeihrauchReducible_coprod_left f g).weihrauchReducible

/-- Right Weihrauch upper bound for coproduct: $g \le_{\mathrm{W}} f \sqcup g$. -/
theorem weihrauchReducible_coprod_right {X Y U V : Type*}
    (f : Problem X Y) (g : Problem U V) : WeihrauchReducible g (f.coprod g) :=
  (strongWeihrauchReducible_coprod_right f g).weihrauchReducible

/-- Universal least-upper-bound property of `Problem.coprod` for Weihrauch reducibility:
$f \sqcup g \le_{\mathrm{W}} h \iff (f \le_{\mathrm{W}} h \wedge g \le_{\mathrm{W}} h)$. -/
theorem coprod_weihrauchReducible_iff {X Y U V W Z : Type*}
    {f : Problem X Y} {g : Problem U V} {h : Problem W Z} :
    WeihrauchReducible (f.coprod g) h ↔ WeihrauchReducible f h ∧ WeihrauchReducible g h := by
  refine ⟨fun hfg ↦ ⟨(weihrauchReducible_coprod_left f g).trans hfg,
      (weihrauchReducible_coprod_right f g).trans hfg⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  obtain ⟨Hf, Kf, hcHf, hcKf, hptf⟩ := weihrauchReducible_iff_pointwise.mp hf
  obtain ⟨Hg, Kg, hcHg, hcKg, hptg⟩ := weihrauchReducible_iff_pointwise.mp hg
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    branchZeroOp (fun s ↦ (Part.some (tailStream s)).bind Hf)
      (fun s ↦ (Part.some (tailStream s)).bind Hg)
  have hcH : IsType2Computable H :=
    isType2Computable_branchZeroOp (hcHf.comp isType2Computable_tailStream)
      (hcHg.comp isType2Computable_tailStream)
  let tailPair : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun sr ↦ ((Part.some (fstStream sr)).bind fun s ↦ Part.some (tailStream s)).bind fun p ↦
      (Part.some (sndStream sr)).map fun r ↦ pairStream p r
  have hcTailPair : IsType2Computable tailPair :=
    (isType2Computable_tailStream.comp isType2Computable_fstStream).pair
      isType2Computable_sndStream
  let K : (ℕ → ℕ) →. (ℕ → ℕ) :=
    branchZeroOp
      (fun sr ↦ ((tailPair sr).bind Kf).bind fun q ↦ Part.some (prependTag 0 q))
      (fun sr ↦ ((tailPair sr).bind Kg).bind fun q ↦ Part.some (prependTag 1 q))
  have hcK : IsType2Computable K :=
    isType2Computable_branchZeroOp
      ((isType2Computable_prependTag 0).comp (hcKf.comp hcTailPair))
      ((isType2Computable_prependTag 1).comp (hcKg.comp hcTailPair))
  refine weihrauchReducible_iff_pointwise.mpr ⟨H, K, hcH, hcK, fun s xu hxu hne ↦ ?_⟩
  have hpair0 : ∀ r : ℕ → ℕ, pairStream s r 0 = s 0 := fun r ↦ by
    simpa using pairStream_two_mul s r 0
  have hmem_tp : ∀ r : ℕ → ℕ, pairStream (tailStream s) r ∈ tailPair (pairStream s r) := fun r ↦
    Part.mem_bind_iff.mpr ⟨tailStream s, Part.mem_bind_iff.mpr ⟨s, by simp, Part.mem_some _⟩,
      (Part.mem_map_iff _).mpr ⟨r, by simp, rfl⟩⟩
  rcases Representation.mem_sum_iff.mp hxu with ⟨hs0, x, hxp, rfl⟩ | ⟨hs1, u, hup, rfl⟩
  · rw [← tailStream_eq_tailSeq] at hxp
    have hfx : (f.toMultifunction x).Nonempty := by obtain ⟨_, y, hy, rfl⟩ := hne; exact ⟨y, hy⟩
    obtain ⟨hp, hhp, w₀, hwp, hhw, hKf⟩ := hptf hxp hfx
    refine ⟨hp, ?_, w₀, hwp, hhw, fun r z hzr hzw ↦ ?_⟩
    · dsimp only [H, branchZeroOp]; simp only [hs0, ↓reduceIte]
      exact Part.mem_bind_iff.mpr ⟨tailStream s, Part.mem_some _, hhp⟩
    · obtain ⟨q, hq, y, hyq, hyx⟩ := hKf hzr hzw
      refine ⟨prependTag 0 q, ?_, Sum.inl y, by simp [hyq], ⟨y, hyx, rfl⟩⟩
      dsimp only [K, branchZeroOp]; simp only [hpair0 r, hs0, ↓reduceIte]
      exact Part.mem_bind_iff.mpr
        ⟨q, Part.mem_bind_iff.mpr ⟨pairStream (tailStream s) r, hmem_tp r, hq⟩, Part.mem_some _⟩
  · rw [← tailStream_eq_tailSeq] at hup
    have hgu : (g.toMultifunction u).Nonempty := by obtain ⟨_, v, hv, rfl⟩ := hne; exact ⟨v, hv⟩
    obtain ⟨hp, hhp, w₀, hwp, hhw, hKg⟩ := hptg hup hgu
    refine ⟨hp, ?_, w₀, hwp, hhw, fun r z hzr hzw ↦ ?_⟩
    · dsimp only [H, branchZeroOp]; simp only [hs1, Nat.one_ne_zero, ↓reduceIte]
      exact Part.mem_bind_iff.mpr ⟨tailStream s, Part.mem_some _, hhp⟩
    · obtain ⟨q, hq, v, hvq, hvu⟩ := hKg hzr hzw
      refine ⟨prependTag 1 q, ?_, Sum.inr v, by simp [hvq], ⟨v, hvu, rfl⟩⟩
      dsimp only [K, branchZeroOp]; simp only [hpair0 r, hs1, Nat.one_ne_zero, ↓reduceIte]
      exact Part.mem_bind_iff.mpr
        ⟨q, Part.mem_bind_iff.mpr ⟨pairStream (tailStream s) r, hmem_tp r, hq⟩, Part.mem_some _⟩

/-- Countable parallelization is extensive under strong Weihrauch reducibility:
$f \le_{\mathrm{sW}} \widehat{f}$. -/
theorem strongWeihrauchReducible_parallelize {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchReducible f f.infParallel := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (tupleStream fun _ ↦ p), fun r ↦ Part.some (untupleStream r 0),
      isType2Computable_diagTuple, isType2Computable_untupleStream 0,
      fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩
  refine ⟨tupleStream fun _ ↦ p, Part.mem_some _, fun _ ↦ x, by simp [hxp],
    ⟨fun _ ↦ y₀, fun _ ↦ hy₀⟩, fun r ys hysr hys_rel ↦ ?_⟩
  exact ⟨untupleStream r 0, Part.mem_some _, ys 0,
    untupleStream_eq_unpairSeq.symm ▸ (Representation.mem_seqRep_iff.mp hysr) 0, hys_rel 0⟩

/-- Countable parallelization is extensive under Weihrauch reducibility:
$f \le_{\mathrm{W}} \widehat{f}$. -/
theorem weihrauchReducible_parallelize {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible f f.infParallel :=
  (strongWeihrauchReducible_parallelize f).weihrauchReducible

/-- Countable parallelization is monotone with respect to strong Weihrauch reducibility:
$f \le_{\mathrm{sW}} g \implies \widehat{f} \le_{\mathrm{sW}} \widehat{g}$. -/
theorem StrongWeihrauchReducible.parallelize {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : StrongWeihrauchReducible f g) :
    StrongWeihrauchReducible f.infParallel g.infParallel := by
  classical
  obtain ⟨H, K, hcH, hcK, hpt⟩ := strongWeihrauchReducible_iff_pointwise.mp h
  obtain ⟨Hhat, hcHhat, hHhat⟩ := exists_parallelizeStreamOp hcH
  obtain ⟨Khat, hcKhat, hKhat⟩ := exists_parallelizeStreamOp hcK
  refine strongWeihrauchReducible_iff_pointwise.mpr ⟨Hhat, Khat, hcHhat, hcKhat,
    fun p xs hxs ⟨ys₀, hys₀⟩ ↦ ?_⟩
  have hxs_k : ∀ k : ℕ, xs k ∈ f.ρX (untupleStream p k) :=
    untupleStream_eq_unpairSeq.symm ▸ Representation.mem_seqRep_iff.mp hxs
  choose hps hhps us hus hgus hKpt using fun k : ℕ ↦ hpt (hxs_k k) ⟨ys₀ k, hys₀ k⟩
  choose vs₀ hvs₀ using hgus
  refine ⟨tupleStream hps, (hHhat p (tupleStream hps)).mpr (by simpa using hhps), us,
    Representation.mem_seqRep_iff.mpr (by simpa using hus), ⟨vs₀, hvs₀⟩,
    fun r vs hvsr hvs_rel ↦ ?_⟩
  have hvs_k : ∀ k : ℕ, vs k ∈ g.ρY (untupleStream r k) :=
    untupleStream_eq_unpairSeq.symm ▸ Representation.mem_seqRep_iff.mp hvsr
  choose qs hqs ys hysq hys_rel' using fun k : ℕ ↦ hKpt k (hvs_k k) (hvs_rel k)
  exact ⟨tupleStream qs, (hKhat r (tupleStream qs)).mpr (by simpa using hqs), ys,
    Representation.mem_seqRep_iff.mpr (by simpa using hysq), hys_rel'⟩

/-- Countable parallelization is monotone with respect to Weihrauch reducibility:
$f \le_{\mathrm{W}} g \implies \widehat{f} \le_{\mathrm{W}} \widehat{g}$. -/
theorem WeihrauchReducible.parallelize {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : WeihrauchReducible f g) :
    WeihrauchReducible f.infParallel g.infParallel := by
  classical
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp h
  obtain ⟨Hhat, hcHhat, hHhat⟩ := exists_parallelizeStreamOp hcH
  obtain ⟨Khat₀, hcKhat₀, hKhat₀⟩ := exists_parallelizeStreamOp hcK
  let zipOp : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun pr ↦ Part.some (tupleStream fun k ↦
      pairStream (untupleStream (fstStream pr) k) (untupleStream (sndStream pr) k))
  let Khat : (ℕ → ℕ) →. (ℕ → ℕ) := fun pr ↦ (zipOp pr).bind Khat₀
  refine weihrauchReducible_iff_pointwise.mpr ⟨Hhat, Khat, hcHhat,
    hcKhat₀.comp isType2Computable_zipTuple, fun p xs hxs ⟨ys₀, hys₀⟩ ↦ ?_⟩
  have hxs_k : ∀ k : ℕ, xs k ∈ f.ρX (untupleStream p k) :=
    untupleStream_eq_unpairSeq.symm ▸ Representation.mem_seqRep_iff.mp hxs
  choose hps hhps us hus hgus hKpt using fun k : ℕ ↦ hpt (hxs_k k) ⟨ys₀ k, hys₀ k⟩
  choose vs₀ hvs₀ using hgus
  refine ⟨tupleStream hps, (hHhat p (tupleStream hps)).mpr (by simpa using hhps), us,
    Representation.mem_seqRep_iff.mpr (by simpa using hus), ⟨vs₀, hvs₀⟩,
    fun r vs hvsr hvs_rel ↦ ?_⟩
  have hvs_k : ∀ k : ℕ, vs k ∈ g.ρY (untupleStream r k) :=
    untupleStream_eq_unpairSeq.symm ▸ Representation.mem_seqRep_iff.mp hvsr
  choose qs hqs ys hysq hys_rel' using fun k : ℕ ↦ hKpt k (hvs_k k) (hvs_rel k)
  have hmem_K : tupleStream qs ∈ Khat (pairStream p r) :=
    Part.mem_bind_iff.mpr ⟨tupleStream fun k ↦ pairStream (untupleStream p k) (untupleStream r k),
      by simp [zipOp], (hKhat₀ _ (tupleStream qs)).mpr (by simpa using hqs)⟩
  exact ⟨tupleStream qs, hmem_K, ys, Representation.mem_seqRep_iff.mpr (by simpa using hysq),
    hys_rel'⟩

/-- Countable parallelization preserves strong Weihrauch equivalence. -/
theorem StrongWeihrauchEquiv.parallelize {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : StrongWeihrauchEquiv f g) :
    StrongWeihrauchEquiv f.infParallel g.infParallel := ⟨h.1.parallelize, h.2.parallelize⟩

/-- Countable parallelization preserves Weihrauch equivalence. -/
theorem WeihrauchEquiv.parallelize {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (h : WeihrauchEquiv f g) :
    WeihrauchEquiv f.infParallel g.infParallel := ⟨h.1.parallelize, h.2.parallelize⟩

/-- Countable parallelization is idempotent up to strong Weihrauch equivalence:
$\widehat{\widehat{f}} \equiv_{\mathrm{sW}} \widehat{f}$. -/
theorem parallelize_parallelize_strongWeihrauchEquiv {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchEquiv f.infParallel.infParallel f.infParallel := by
  let Φ : (ℕ → ℕ) → ℕ → ℕ :=
    fun p idx ↦ p (Nat.pair idx.unpair.1.unpair.1 (Nat.pair idx.unpair.1.unpair.2 idx.unpair.2))
  let Ψ : (ℕ → ℕ) → ℕ → ℕ :=
    fun q idx ↦ q (Nat.pair (Nat.pair idx.unpair.1 idx.unpair.2.unpair.1) idx.unpair.2.unpair.2)
  have hΦ : ∀ (p : ℕ → ℕ) (i : ℕ),
      unpairSeq (Φ p) i = unpairSeq (unpairSeq p i.unpair.1) i.unpair.2 :=
    fun p i ↦ funext fun _ ↦ by simp [Φ]
  have hΨ : ∀ (q : ℕ → ℕ) (j k : ℕ),
      unpairSeq (unpairSeq (Ψ q) j) k = unpairSeq q (Nat.pair j k) :=
    fun q j k ↦ funext fun _ ↦ by simp [Ψ]
  refine ⟨strongWeihrauchReducible_iff_pointwise.mpr
      ⟨fun p ↦ Part.some (Φ p), fun q ↦ Part.some (Ψ q),
        isType2Computable_transposeAssocLeft, isType2Computable_transposeAssocRight,
        fun p xss hxss ⟨yss₀, hyss₀⟩ ↦ ?_⟩,
    strongWeihrauchReducible_iff_pointwise.mpr
      ⟨fun q ↦ Part.some (Ψ q), fun p ↦ Part.some (Φ p),
        isType2Computable_transposeAssocRight, isType2Computable_transposeAssocLeft,
        fun q xs hxs ⟨ys₀, hys₀⟩ ↦ ?_⟩⟩
  · refine ⟨Φ p, Part.mem_some _, fun i ↦ xss i.unpair.1 i.unpair.2,
      Representation.mem_seqRep_iff.mpr fun i ↦ hΦ p i ▸
        Representation.mem_seqRep_iff.mp (Representation.mem_seqRep_iff.mp hxss i.unpair.1)
          i.unpair.2,
      ⟨fun i ↦ yss₀ i.unpair.1 i.unpair.2, fun i ↦ hyss₀ i.unpair.1 i.unpair.2⟩,
      fun r ys hysr hys_rel ↦ ⟨Ψ r, Part.mem_some _, fun j k ↦ ys (Nat.pair j k),
        Representation.mem_seqRep_iff.mpr fun j ↦ Representation.mem_seqRep_iff.mpr fun k ↦
          hΨ r j k ▸ Representation.mem_seqRep_iff.mp hysr (Nat.pair j k),
        fun j k ↦ by simpa using hys_rel (Nat.pair j k)⟩⟩
  · refine ⟨Ψ q, Part.mem_some _, fun j k ↦ xs (Nat.pair j k),
      Representation.mem_seqRep_iff.mpr fun j ↦ Representation.mem_seqRep_iff.mpr fun k ↦
        hΨ q j k ▸ Representation.mem_seqRep_iff.mp hxs (Nat.pair j k),
      ⟨fun j k ↦ ys₀ (Nat.pair j k), fun j k ↦ hys₀ (Nat.pair j k)⟩,
      fun r yss hyssr hyss_rel ↦ ⟨Φ r, Part.mem_some _, fun i ↦ yss i.unpair.1 i.unpair.2,
        Representation.mem_seqRep_iff.mpr fun i ↦ hΦ r i ▸
          Representation.mem_seqRep_iff.mp (Representation.mem_seqRep_iff.mp hyssr i.unpair.1)
            i.unpair.2,
        fun i ↦ by simpa using hyss_rel i.unpair.1 i.unpair.2⟩⟩

/-- Countable parallelization is idempotent up to Weihrauch equivalence:
$\widehat{\widehat{f}} \equiv_{\mathrm{W}} \widehat{f}$. -/
theorem parallelize_parallelize_weihrauchEquiv {X Y : Type*} (f : Problem X Y) :
    WeihrauchEquiv f.infParallel.infParallel f.infParallel :=
  (parallelize_parallelize_strongWeihrauchEquiv f).weihrauchEquiv

end LatticeOperations

end Computability

/-! ### Baire reflection of computational problems -/

namespace Weihrauch.Problem

open Computability

section ToBaire

variable {X Y : Type*}

/-- Canonical Baire-space reflection of a problem $f : \subseteq (X, \rho_X) \rightrightarrows
(Y, \rho_Y)$, sending each $\rho_X$-name $p$ of $x \in \mathrm{dom}(f)$ to the set of
$\rho_Y$-names of elements of $f(x)$ (and to $\emptyset$ outside $\mathrm{dom}(f \circ \rho_X)$)
in `Problem (ℕ → ℕ) (ℕ → ℕ)`. -/
def toBaire (f : Problem X Y) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ⟨Representation.idBaire, Representation.idBaire, ⟨fun p ↦
    {q : ℕ → ℕ | ∃ x ∈ f.ρX p, (f.toMultifunction x).Nonempty ∧
      ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x}⟩⟩

/-- Definitional equality for `Weihrauch.Problem.toBaire`. -/
theorem toBaire_def (f : Problem X Y) :
    f.toBaire = ⟨Representation.idBaire, Representation.idBaire, ⟨fun p ↦
      {q : ℕ → ℕ | ∃ x ∈ f.ρX p, (f.toMultifunction x).Nonempty ∧
        ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x}⟩⟩ := by rfl

/-- The input representation of `f.toBaire` is `Representation.idBaire`. -/
@[simp, grind =] theorem toBaire_ρX (f : Problem X Y) :
    f.toBaire.ρX = Representation.idBaire := by rfl

/-- The output representation of `f.toBaire` is `Representation.idBaire`. -/
@[simp, grind =] theorem toBaire_ρY (f : Problem X Y) :
    f.toBaire.ρY = Representation.idBaire := by rfl

/-- A stream `q` is a valid output of `f.toBaire` on `p` iff `p` names some `x ∈ f.dom` and `q`
names some `y ∈ f.toMultifunction x`. -/
@[simp, grind =] theorem mem_toBaire_toMultifunction_iff {f : Problem X Y} {p q : ℕ → ℕ} :
    q ∈ f.toBaire.toMultifunction p ↔
      ∃ x ∈ f.ρX p, (f.toMultifunction x).Nonempty ∧
        ∃ y ∈ f.ρY q, y ∈ f.toMultifunction x := Iff.rfl

/-- `f.toBaire` has the exact same partial stream realizers as `f`. -/
theorem isPartialRealizer_toBaire_iff {f : Problem X Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    f.toBaire.IsPartialRealizer F ↔ f.IsPartialRealizer F := by
  rw [isPartialRealizer_iff, isPartialRealizer_iff]
  refine ⟨fun h p x hxp ⟨y₀, hy₀⟩ ↦ ?_, fun h p p' hpp' ⟨_, x, hxp, hne, _⟩ ↦ ?_⟩
  · obtain ⟨q₀, hq₀⟩ := f.ρY.exists_mem y₀
    have hmem_p : p ∈ f.toBaire.ρX p := by simp
    obtain ⟨q, hqp, q', hqq', x', hx'p, -, y, hyq', hyx'⟩ :=
      h hmem_p ⟨q₀, x, hxp, ⟨y₀, hy₀⟩, y₀, hq₀, hy₀⟩
    have hqq : q' = q := by simpa using hqq'
    exact ⟨q, hqp, y, hqq ▸ hyq', Part.mem_unique hx'p hxp ▸ hyx'⟩
  · have hpp : p' = p := by simpa using hpp'
    subst hpp
    obtain ⟨q, hqp, y, hyq, hyx⟩ := h hxp hne
    have hmem_q : q ∈ f.toBaire.ρY q := by simp
    exact ⟨q, hqp, q, hmem_q, x, hxp, hne, y, hyq, hyx⟩

end ToBaire

end Weihrauch.Problem

/-! ### Poset and join-semilattice of Weihrauch degrees, and closure operator -/

namespace Computability

open Weihrauch

section WeihrauchDegrees

/-- Every problem $f$ is strongly Weihrauch equivalent to its Baire-space reflection `f.toBaire`. -/
theorem strongWeihrauchEquiv_toBaire {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchEquiv f f.toBaire := by
  have hid : ∀ G : (ℕ → ℕ) →. (ℕ → ℕ),
      (fun p : ℕ → ℕ ↦ (PFun.id (ℕ → ℕ) p).bind fun hp ↦ (G hp).bind (PFun.id (ℕ → ℕ))) = G := by
    refine fun G ↦ PFun.ext fun p q ↦ ?_
    rw [Part.mem_bind_iff]
    refine ⟨fun ⟨hp, hhp, hq⟩ ↦ ?_, fun hq ↦ ?_⟩
    · rw [PFun.id_apply, Part.mem_some_iff] at hhp
      obtain ⟨r, hr, hqr⟩ := Part.mem_bind_iff.mp hq
      rw [PFun.id_apply, Part.mem_some_iff] at hqr
      exact hqr ▸ hhp ▸ hr
    · exact ⟨p, Part.mem_some p, Part.mem_bind_iff.mpr ⟨q, hq, Part.mem_some q⟩⟩
  refine ⟨⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun G hG ↦ ?_⟩,
    ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
      fun G hG ↦ ?_⟩⟩
  · rw [hid G]; exact Problem.isPartialRealizer_toBaire_iff.mp hG
  · rw [hid G]; exact Problem.isPartialRealizer_toBaire_iff.mpr hG

/-- Every problem $f$ is Weihrauch equivalent to its Baire-space reflection `f.toBaire`. -/
theorem weihrauchEquiv_toBaire {X Y : Type*} (f : Problem X Y) :
    WeihrauchEquiv f f.toBaire := (strongWeihrauchEquiv_toBaire f).weihrauchEquiv

/-- Left `Problem.toBaire` invariance of `WeihrauchReducible`. -/
theorem weihrauchReducible_toBaire_left {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchReducible f.toBaire g ↔ WeihrauchReducible f g :=
  ⟨(weihrauchEquiv_toBaire f).1.trans, (weihrauchEquiv_toBaire f).2.trans⟩

/-- Right `Problem.toBaire` invariance of `WeihrauchReducible`. -/
theorem weihrauchReducible_toBaire_right {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchReducible f g.toBaire ↔ WeihrauchReducible f g :=
  ⟨fun h ↦ h.trans (weihrauchEquiv_toBaire g).2, fun h ↦ h.trans (weihrauchEquiv_toBaire g).1⟩

/-- `Preorder` structure on `Problem X Y` given by computable `WeihrauchReducible` and
`WeihrauchStrictLt` (non-instance, matching `Weihrauch.Problem.weihrauchPreorder`). -/
@[instance_reducible]
def computableWeihrauchPreorder (X Y : Type*) : Preorder (Problem X Y) where
  le := WeihrauchReducible
  lt := WeihrauchStrictLt
  le_refl := WeihrauchReducible.refl
  le_trans _ _ _ := WeihrauchReducible.trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- `IsPreorder` instance for `WeihrauchReducible` on `Problem X Y`. -/
instance instIsPreorderWeihrauchReducible {X Y : Type*} :
    IsPreorder (Problem X Y) WeihrauchReducible where
  refl := WeihrauchReducible.refl
  trans _ _ _ := WeihrauchReducible.trans

/-- Setoid of Weihrauch equivalence (`AntisymmRel WeihrauchReducible`) on Baire-space problems. -/
@[instance_reducible]
def baireWeihrauchSetoid : Setoid (Problem (ℕ → ℕ) (ℕ → ℕ)) :=
  AntisymmRel.setoid (Problem (ℕ → ℕ) (ℕ → ℕ)) WeihrauchReducible

/-- Definitional equality for `baireWeihrauchSetoid`. -/
theorem baireWeihrauchSetoid_def :
    baireWeihrauchSetoid = AntisymmRel.setoid (Problem (ℕ → ℕ) (ℕ → ℕ)) WeihrauchReducible :=
  by rfl

/-- The small `Type` of computable Weihrauch degrees, constructed as the `Antisymmetrization`
quotient of `Problem (ℕ → ℕ) (ℕ → ℕ)` modulo `WeihrauchReducible`. -/
def WeihrauchDegree : Type :=
  Antisymmetrization (Problem (ℕ → ℕ) (ℕ → ℕ)) WeihrauchReducible

/-- Definitional equality for `WeihrauchDegree`. -/
theorem weihrauchDegree_def :
    WeihrauchDegree = Antisymmetrization (Problem (ℕ → ℕ) (ℕ → ℕ)) WeihrauchReducible := by rfl

/-- Canonical partial order on `WeihrauchDegree` induced by `WeihrauchReducible`. -/
instance instPartialOrderWeihrauchDegree : PartialOrder WeihrauchDegree where
  le := Quotient.lift₂ (s₁ := baireWeihrauchSetoid) (s₂ := baireWeihrauchSetoid)
    WeihrauchReducible fun _ _ _ _ h₁ h₂ ↦
      propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  lt := Quotient.lift₂ (s₁ := baireWeihrauchSetoid) (s₂ := baireWeihrauchSetoid)
    WeihrauchStrictLt fun _ _ _ _ h₁ h₂ ↦
      propext
        ⟨fun h ↦ ⟨h₁.2.trans (h.1.trans h₂.1), fun hge ↦ h.2 (h₂.1.trans (hge.trans h₁.2))⟩,
          fun h ↦ ⟨h₁.1.trans (h.1.trans h₂.2), fun hge ↦ h.2 (h₂.2.trans (hge.trans h₁.1))⟩⟩
  le_refl a := Quotient.inductionOn a WeihrauchReducible.refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ WeihrauchReducible.trans
  lt_iff_le_not_ge a b := Quotient.inductionOn₂ a b fun _ _ ↦ Iff.rfl
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ hab hba ↦
    Quotient.sound (s := baireWeihrauchSetoid) ⟨hab, hba⟩

/-- Join-semilattice structure on `WeihrauchDegree` with supremum induced by `Problem.coprod`. -/
instance instSemilatticeSupWeihrauchDegree : SemilatticeSup WeihrauchDegree where
  sup := Quotient.map₂ (sa := baireWeihrauchSetoid) (sb := baireWeihrauchSetoid)
    (sc := baireWeihrauchSetoid)
    (fun f g : Problem (ℕ → ℕ) (ℕ → ℕ) ↦ (f.coprod g).toBaire)
    (fun f₁ f₂ hf g₁ g₂ hg ↦
      ⟨weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
          (coprod_weihrauchReducible_iff.mpr
            ⟨hf.1.trans (weihrauchReducible_coprod_left f₂ g₂),
              hg.1.trans (weihrauchReducible_coprod_right f₂ g₂)⟩)),
        weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
          (coprod_weihrauchReducible_iff.mpr
            ⟨hf.2.trans (weihrauchReducible_coprod_left f₁ g₁),
              hg.2.trans (weihrauchReducible_coprod_right f₁ g₁)⟩))⟩)
  le_sup_left a b := Quotient.inductionOn₂ a b fun f g ↦
    weihrauchReducible_toBaire_right.mpr (weihrauchReducible_coprod_left f g)
  le_sup_right a b := Quotient.inductionOn₂ a b fun f g ↦
    weihrauchReducible_toBaire_right.mpr (weihrauchReducible_coprod_right f g)
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ hfh hgh ↦
    weihrauchReducible_toBaire_left.mpr (coprod_weihrauchReducible_iff.mpr ⟨hfh, hgh⟩)

/-- Countable parallelization descends to a bundled `ClosureOperator` on `WeihrauchDegree`. -/
def parallelizeClosure : ClosureOperator WeihrauchDegree where
  toFun := Quotient.map (sa := baireWeihrauchSetoid) (sb := baireWeihrauchSetoid)
    (fun f : Problem (ℕ → ℕ) (ℕ → ℕ) ↦ f.infParallel.toBaire)
    (fun _ _ hf ↦
      ⟨weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr hf.1.parallelize),
        weihrauchReducible_toBaire_left.mpr
          (weihrauchReducible_toBaire_right.mpr hf.2.parallelize)⟩)
  monotone' a b := Quotient.inductionOn₂ a b fun _ _ hfg ↦
    weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr hfg.parallelize)
  le_closure' a := Quotient.inductionOn a fun f ↦
    weihrauchReducible_toBaire_right.mpr (weihrauchReducible_parallelize f)
  idempotent' a := Quotient.inductionOn a fun f ↦
    Quotient.sound (s := baireWeihrauchSetoid)
      ⟨weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
          ((weihrauchEquiv_toBaire f.infParallel).2.parallelize.trans
            (parallelize_parallelize_weihrauchEquiv f).1)),
        weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
          ((parallelize_parallelize_weihrauchEquiv f).2.trans
            (weihrauchEquiv_toBaire f.infParallel).1.parallelize))⟩

end WeihrauchDegrees

end Computability

namespace Weihrauch.Problem

open Computability

section DegreeMap

/-- Maps any universe-polymorphic computational problem `f : Problem X Y` to its computable
Weihrauch degree `[f.toBaire]_W : Computability.WeihrauchDegree`. -/
def degree {X Y : Type*} (f : Problem X Y) : Computability.WeihrauchDegree :=
  toAntisymmetrization WeihrauchReducible f.toBaire

/-- Definitional equality for `Weihrauch.Problem.degree`. -/
theorem degree_def {X Y : Type*} (f : Problem X Y) :
    f.degree = toAntisymmetrization WeihrauchReducible f.toBaire := by rfl

/-- Degree order `f.degree ≤ g.degree` coincides with `WeihrauchReducible f g`. -/
@[simp, grind =] theorem degree_le_degree_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    f.degree ≤ g.degree ↔ WeihrauchReducible f g :=
  weihrauchReducible_toBaire_left.trans weihrauchReducible_toBaire_right

/-- Strict degree order `f.degree < g.degree` coincides with `WeihrauchStrictLt f g`. -/
@[simp, grind =] theorem degree_lt_degree_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    f.degree < g.degree ↔ WeihrauchStrictLt f g := by
  rw [lt_iff_le_not_ge, degree_le_degree_iff, degree_le_degree_iff, weihrauchStrictLt_iff]

/-- Equality of Weihrauch degrees `f.degree = g.degree` coincides with `WeihrauchEquiv f g`. -/
@[simp, grind =] theorem degree_eq_degree_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    f.degree = g.degree ↔ Computability.WeihrauchEquiv f g := by
  rw [le_antisymm_iff, degree_le_degree_iff, degree_le_degree_iff,
    Computability.weihrauchEquiv_iff]

/-- The Weihrauch degree of `f.coprod g` equals the binary supremum `f.degree ⊔ g.degree`. -/
@[simp, grind =] theorem degree_coprod {X Y U V : Type*} (f : Problem X Y) (g : Problem U V) :
    (f.coprod g).degree = f.degree ⊔ g.degree :=
  Quotient.sound (s := baireWeihrauchSetoid)
    ⟨weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
        (coprod_weihrauchReducible_iff.mpr
          ⟨(weihrauchEquiv_toBaire f).1.trans (weihrauchReducible_coprod_left f.toBaire g.toBaire),
            (weihrauchEquiv_toBaire g).1.trans
              (weihrauchReducible_coprod_right f.toBaire g.toBaire)⟩)),
      weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
        (coprod_weihrauchReducible_iff.mpr
          ⟨(weihrauchEquiv_toBaire f).2.trans (weihrauchReducible_coprod_left f g),
            (weihrauchEquiv_toBaire g).2.trans (weihrauchReducible_coprod_right f g)⟩))⟩

end DegreeMap

end Weihrauch.Problem

namespace Computability

open Weihrauch

/-- `parallelizeClosure` maps the degree of any problem `f` to `f.infParallel.degree`. -/
@[simp, grind =] theorem parallelizeClosure_degree {X Y : Type*} (f : Problem X Y) :
    parallelizeClosure f.degree = f.infParallel.degree :=
  Quotient.sound (s := baireWeihrauchSetoid)
    ⟨weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
        (weihrauchEquiv_toBaire f).2.parallelize),
      weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr
        (weihrauchEquiv_toBaire f).1.parallelize)⟩

/-! ### Non-vacuity and strict separation witnesses -/

section Witnesses

/-- Concrete separation witness on Baire space: the identity problem is strictly Weihrauch
reducible to outputting an uncomputable stream (`exists_not_computable_stream`). -/
theorem exists_weihrauchStrictLt_baire :
    ∃ f g : Problem (ℕ → ℕ) (ℕ → ℕ), WeihrauchStrictLt f g := by
  obtain ⟨q₀, hq₀⟩ := exists_not_computable_stream
  let f : Problem (ℕ → ℕ) (ℕ → ℕ) := Problem.ofFun Representation.idBaire Representation.idBaire id
  let g : Problem (ℕ → ℕ) (ℕ → ℕ) :=
    Problem.ofFun Representation.idBaire Representation.idBaire (fun _ ↦ q₀)
  refine ⟨f, g, ⟨?_, fun hgf ↦ hq₀ ?_⟩⟩
  · refine weihrauchReducible_iff_pointwise.mpr
      ⟨PFun.id (ℕ → ℕ), fun pr ↦ Part.some (fstStream pr), IsType2Computable.id,
        isType2Computable_fstStream, fun p x hxp _ ↦ ?_⟩
    have hxp' : x = p := by simpa [f] using hxp
    subst hxp'
    exact ⟨x, Part.mem_some x, x, by simp [g], ⟨q₀, rfl⟩,
      fun r _ _ _ ↦ ⟨x, by simp, x, by simp [f], rfl⟩⟩
  · obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hgf
    have hdom0 : (fun _ : ℕ ↦ 0) ∈ g.ρX (fun _ ↦ 0) := by simp [g]
    obtain ⟨hp, hhp, u, hup, -, hK⟩ := hpt hdom0 ⟨q₀, rfl⟩
    have hu_eq : u = hp := by simpa [f] using hup
    subst hu_eq
    have hcod_u : u ∈ f.ρY u := by simp [f]
    obtain ⟨q, hq, y, hyq, hyg⟩ := hK hcod_u rfl
    have hy_q₀ : y = q₀ := by simpa [g] using hyg
    have hy_q : y = q := by simpa [g] using hyq
    have hcomp_u : Computable u := hcH.computable_of_mem (Computable.const 0) hhp
    have hcomp_q : Computable q :=
      hcK.computable_of_mem (computable_pairStream (Computable.const 0) hcomp_u) hq
    exact hy_q₀ ▸ hy_q ▸ hcomp_q

/-- Positive non-vacuity witness for `Weihrauch.Problem.IsPartialRealizer` on Baire space. -/
theorem exists_problem_isPartialRealizer_baire :
    ∃ (f : Problem (ℕ → ℕ) (ℕ → ℕ)) (F : (ℕ → ℕ) →. (ℕ → ℕ)), f.IsPartialRealizer F :=
  ⟨Problem.ofFun Representation.idBaire Representation.idBaire id, PFun.id (ℕ → ℕ),
    Problem.isPartialRealizer_ofFun_iff.mpr (IsRealizer.id Representation.idBaire)⟩

/-- Negative non-tautology witness for `Weihrauch.Problem.IsPartialRealizer` on Baire space. -/
theorem exists_not_problem_isPartialRealizer_baire :
    ∃ (f : Problem (ℕ → ℕ) (ℕ → ℕ)) (F : (ℕ → ℕ) →. (ℕ → ℕ)), ¬ f.IsPartialRealizer F := by
  let f : Problem (ℕ → ℕ) (ℕ → ℕ) := Problem.ofFun Representation.idBaire Representation.idBaire id
  refine ⟨f, fun _ ↦ Part.none, fun h ↦ ?_⟩
  have h0 : (fun _ : ℕ ↦ 0) ∈ f.ρX (fun _ ↦ 0) := by simp [f]
  obtain ⟨_, hmem, -⟩ := h h0 ⟨fun _ ↦ 0, rfl⟩
  exact Part.notMem_none _ hmem

/-- `WeihrauchDegree` has at least two distinct elements. -/
instance instNontrivialWeihrauchDegree : Nontrivial WeihrauchDegree := by
  obtain ⟨f, g, hlt⟩ := exists_weihrauchStrictLt_baire
  exact ⟨⟨f.degree, g.degree, (Problem.degree_lt_degree_iff.mpr hlt).ne⟩⟩

end Witnesses

end Computability
