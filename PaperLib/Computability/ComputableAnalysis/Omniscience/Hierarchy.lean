module

public import PaperLib.Computability.ComputableAnalysis.Omniscience.Parallelization

/-!
# Reductions and Strict Separations in the Weihrauch Omniscience Hierarchy

This module establishes the positive Weihrauch reductions, topological and recursion-theoretic
non-reducibility separations, and strict Weihrauch degree inequalities among
$\mathrm{id}_{\mathbb{N}^\mathbb{N}}$, $\mathrm{LLPO}$, $\mathrm{LPO}$, $\mathrm{WKL}$, and
$\lim$ on top of `Omniscience.Parallelization`:

- Positive strong and ordinary Weihrauch reductions (`strongWeihrauchReducible_llpo_lpo`,
  `strongWeihrauchReducible_lpo_lim`, `strongWeihrauchReducible_parallelize_lim_lim`,
  `strongWeihrauchReducible_wkl_lim`, `strongWeihrauchReducible_llpo_wkl`,
  `weihrauchReducible_id_llpo`).
- Topological separations on canonical `Weihrauch.Problem.WeihrauchLe` (`not_weihrauchLe_lpo_wkl`,
  `not_weihrauchLe_llpo_id`, `not_weihrauchLe_wkl_llpo`) and recursion-theoretic halting
  separations (`not_weihrauchReducible_lim_lpo`, `not_weihrauchReducible_lim_wkl`).
- Strict Weihrauch orderings (`weihrauchStrictLt_id_llpo`, `weihrauchStrictLt_llpo_lpo`,
  `weihrauchStrictLt_lpo_lim`, `weihrauchStrictLt_llpo_wkl`, `weihrauchStrictLt_wkl_lim`) and the
  corresponding strict inequalities in `WeihrauchDegree`.

## Main declarations

- `Computability.strongWeihrauchReducible_llpo_lpo`,
  `Computability.weihrauchReducible_llpo_lpo`,
  `Computability.strongWeihrauchReducible_lpo_lim`,
  `Computability.weihrauchReducible_lpo_lim`,
  `Computability.strongWeihrauchReducible_parallelize_lim_lim`,
  `Computability.strongWeihrauchReducible_wkl_lim`,
  `Computability.weihrauchReducible_wkl_lim`,
  `Computability.strongWeihrauchReducible_llpo_wkl`,
  `Computability.weihrauchReducible_llpo_wkl`,
  `Computability.weihrauchReducible_id_llpo`: positive Weihrauch reductions.
- `Computability.not_weihrauchLe_lpo_wkl`,
  `Computability.not_weihrauchReducible_lpo_wkl`,
  `Computability.not_weihrauchReducible_lpo_llpo`,
  `Computability.not_weihrauchReducible_lim_lpo`,
  `Computability.not_weihrauchReducible_lim_wkl`,
  `Computability.not_weihrauchLe_llpo_id`,
  `Computability.not_weihrauchReducible_llpo_id`,
  `Computability.not_weihrauchLe_wkl_llpo`,
  `Computability.not_weihrauchReducible_wkl_llpo`: topological and recursion-theoretic separations.
- `Computability.weihrauchStrictLt_id_llpo`, `Computability.weihrauchStrictLt_llpo_lpo`,
  `Computability.weihrauchStrictLt_lpo_lim`, `Computability.weihrauchStrictLt_llpo_wkl`,
  `Computability.weihrauchStrictLt_wkl_lim`,
  `Computability.idBaire_degree_lt_llpoProblem_degree`,
  `Computability.llpoProblem_degree_lt_lpoProblem_degree`,
  `Computability.lpoProblem_degree_lt_limProblem_degree`,
  `Computability.llpoProblem_degree_lt_wklProblem_degree`,
  `Computability.wklProblem_degree_lt_limProblem_degree`: strict Weihrauch separations and degree
  inequalities.
-/

public section

namespace Computability

open Weihrauch

/-! ### Private combinators for hierarchy reductions and separations -/

section PrivateCombinators

private lemma primrec_bool_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a ↦ (f a).any (g a) := by
  have hstep : Primrec fun p : α × (Bool × Bool) ↦ p.2.1 || p.2.2 :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr (Primrec.list_map hf hg) (Primrec.const false) hstep.to₂).of_eq
    fun a ↦ ?_
  induction f a with | nil => rfl | cons _ _ ih => simp [ih]

private lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).any (g a) := by
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const false)
    (Computable.option_casesOn (α := (α × ℕ) × (ℕ × Bool))
      (Computable.list_getElem?.comp (hf.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd)
      (Primrec.or.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (hg.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          Computable.snd)).to₂).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hf))).of_eq fun a ↦ ?_
  suffices ∀ k : ℕ, Nat.rec false
      (fun k ih ↦ Option.casesOn (f a)[k]? ih fun b ↦ ih || g a b) k =
      ((f a).take k).any (g a) by simpa using this (f a).length
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]
    by_cases hk : k < (f a).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.any_append]; simp
    · have hle := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]

private lemma binaryWordEquiv_symm_lt_powTwo (w : List Bool) :
    binaryWordEquiv.symm w < 2 ^ (w.length + 1) := by
  suffices binaryWordEquiv.symm w + 2 ≤ 2 ^ (w.length + 1) by omega
  induction w with
  | nil => simp
  | cons b u ih =>
    cases b <;>
      simp only [binaryWordEquiv_symm_cons, List.length_cons, pow_succ',
        Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma pairStream_mem_cylinder {p p' r r' : ℕ → ℕ} {m : ℕ}
    (hp : p' ∈ PiNat.cylinder p m) (hr : r' ∈ PiNat.cylinder r m) :
    pairStream p' r' ∈ PiNat.cylinder (pairStream p r) m := by
  rw [PiNat.mem_cylinder_iff] at hp hr ⊢
  intro idx hidx
  have hdiv : idx.div2 < m := by rw [Nat.div2_val]; omega
  cases hbodd : idx.bodd <;> simp [pairStream_apply, hbodd, hp idx.div2 hdiv, hr idx.div2 hdiv]

end PrivateCombinators

/-! ### Reductions and separations in the Weihrauch hierarchy -/

section Hierarchy

/-- Lesser Limited Omniscience reduces strongly to Limited Omniscience:
$\mathrm{LLPO} \le_{\mathrm{sW}} \mathrm{LPO}$. -/
theorem strongWeihrauchReducible_llpo_lpo :
    StrongWeihrauchReducible llpoProblem lpoProblem := by
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (fstStream p), PFun.id (ℕ → ℕ),
      isType2Computable_fstStream, IsType2Computable.id, fun p x hxp ⟨b₀, hb₀⟩ ↦ ?_⟩
  have hxp' : x = p := by simpa using hxp
  subst x
  have hdom : IsAtMostOneNonzero p := by
    cases b₀ <;> [exact (false_mem_llpoProblem_toMultifunction_iff.mp hb₀).1;
      exact (true_mem_llpoProblem_toMultifunction_iff.mp hb₀).1]
  classical
  refine ⟨fstStream p, Part.mem_some _, fstStream p, by simp,
    ⟨decide (∃ m : ℕ, fstStream p m ≠ 0), by simp⟩, fun r b hbr hbrel ↦
      ⟨r, Part.mem_some r, b, by simpa using hbr, ?_⟩⟩
  rw [mem_lpoProblem_toMultifunction_iff] at hbrel
  cases b
  · have hnone : ¬ ∃ m : ℕ, fstStream p m ≠ 0 := by simpa using hbrel
    push Not at hnone
    exact false_mem_llpoProblem_toMultifunction_iff.mpr ⟨hdom, fun m ↦ by simpa using hnone m⟩
  · obtain ⟨m₀, hm₀⟩ : ∃ m : ℕ, fstStream p m ≠ 0 := by simpa using hbrel
    rw [fstStream_apply] at hm₀
    refine true_mem_llpoProblem_toMultifunction_iff.mpr ⟨hdom, fun k ↦ ?_⟩
    by_contra hk; have := isAtMostOneNonzero_iff.mp hdom hm₀ hk; omega

/-- Lesser Limited Omniscience is Weihrauch reducible to Limited Omniscience:
$\mathrm{LLPO} \le_{\mathrm{W}} \mathrm{LPO}$. -/
theorem weihrauchReducible_llpo_lpo : WeihrauchReducible llpoProblem lpoProblem :=
  strongWeihrauchReducible_llpo_lpo.weihrauchReducible

private def lpoToLimBound (idx : ℕ) : ℕ := idx.unpair.1 + 1

private def lpoToLimVal (w : List ℕ) (idx : ℕ) : ℕ :=
  ((List.range (idx.unpair.1 + 1)).any fun j ↦
    !decide (w[j]? = some 0) && w[j]?.isSome).toNat

private lemma primrec_lpoToLimBound : Primrec lpoToLimBound :=
  Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)

private lemma primrec_lpoToLimVal : Primrec₂ lpoToLimVal := by
  have hbound : Primrec fun p : List ℕ × ℕ ↦ p.2.unpair.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hwj : Primrec fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1[q.2]? :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hpred := Primrec.and.comp
    (Primrec.not.comp (Primrec.eq.decide.comp hwj (Primrec.const (some 0))))
    (Primrec.option_isSome.comp hwj)
  exact (primrec_bool_toNat.comp (primrec_list_any (Primrec.list_range.comp hbound) hpred.to₂)).to₂

/-- Limited Omniscience reduces strongly to the Baire-space limit operator:
$\mathrm{LPO} \le_{\mathrm{sW}} \lim$. -/
theorem strongWeihrauchReducible_lpo_lim : StrongWeihrauchReducible lpoProblem limProblem := by
  classical
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun p ↦ Part.some fun idx ↦ lpoToLimVal (prefixWord p (lpoToLimBound idx)) idx
  have hcH :=
    isType2Computable_of_bounded_prefix primrec_lpoToLimBound.to_comp primrec_lpoToLimVal.to_comp
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨H, PFun.id (ℕ → ℕ), hcH, IsType2Computable.id, fun p x hxp _ ↦ ?_⟩
  have hxp' : x = p := by simpa using hxp
  subst x
  let hp : ℕ → ℕ := fun idx ↦ lpoToLimVal (prefixWord p (lpoToLimBound idx)) idx
  let ps : ℕ → ℕ → ℕ := untupleStream hp
  have hps_eval : ∀ k n : ℕ, ps k n = (decide (∃ j ≤ k, p j ≠ 0)).toNat := fun k n ↦ by
    dsimp only [ps]; rw [untupleStream_apply]; dsimp only [hp, lpoToLimVal, lpoToLimBound]
    rw [Nat.unpair_pair]; dsimp only; congr 1; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨fun ⟨j, hj, hne, _⟩ ↦ ⟨j, by omega, ?_⟩, fun ⟨j, hj, hne⟩ ↦ ⟨j, by omega, ?_⟩⟩
    · have hj_lt : j < (prefixWord p (k + 1)).length := by rw [length_prefixWord]; omega
      rw [List.getElem?_eq_getElem hj_lt, getElem_prefixWord] at hne; simpa using hne
    · have hj_lt : j < (prefixWord p (k + 1)).length := by rw [length_prefixWord]; omega
      rw [List.getElem?_eq_getElem hj_lt, getElem_prefixWord]; exact ⟨by simpa using hne, rfl⟩
  let q₀ : ℕ → ℕ := fun _ ↦ (decide (∃ j : ℕ, p j ≠ 0)).toNat
  have hlim : q₀ ∈ limProblem.toMultifunction ps := by
    rw [mem_limProblem_toMultifunction_iff_forall_exists]; intro n
    by_cases hex : ∃ j : ℕ, p j ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      refine ⟨j₀, fun k hk ↦ ?_⟩
      have hex_k : ∃ j ≤ k, p j ≠ 0 := ⟨j₀, hk, hj₀⟩
      have hex' : ∃ j : ℕ, p j ≠ 0 := ⟨j₀, hj₀⟩
      rw [hps_eval]; simp [q₀, hex', hex_k]
    · refine ⟨0, fun k _ ↦ ?_⟩
      have hno_k : ¬ ∃ j ≤ k, p j ≠ 0 := fun ⟨j, _, hj⟩ ↦ hex ⟨j, hj⟩
      rw [hps_eval]; simp [q₀, hex, hno_k]
  refine ⟨hp, Part.mem_some hp, ps, ?_, ⟨q₀, hlim⟩, fun r q hqr hqrel ↦ ?_⟩
  · rw [limProblem_ρX, Representation.mem_seqRep_iff]; intro k
    simp [ps, ← untupleStream_eq_unpairSeq]
  have hqr' : q = r := by simpa using hqr
  subst r
  have hq_eq : q = q₀ :=
    tendsto_nhds_unique (mem_limProblem_toMultifunction_iff.mp hqrel)
      (mem_limProblem_toMultifunction_iff.mp hlim)
  subst q
  refine ⟨q₀, Part.mem_some q₀, decide (∃ j : ℕ, p j ≠ 0), ?_, by simp⟩
  rw [lpoProblem_ρY]; by_cases hex : ∃ j : ℕ, p j ≠ 0 <;> simp [q₀, hex]

/-- Limited Omniscience is Weihrauch reducible to the Baire-space limit operator:
$\mathrm{LPO} \le_{\mathrm{W}} \lim$. -/
theorem weihrauchReducible_lpo_lim : WeihrauchReducible lpoProblem limProblem :=
  strongWeihrauchReducible_lpo_lim.weihrauchReducible

/-- The Baire-space limit operator absorbs countable parallelization under strong Weihrauch
reducibility: $\widehat{\lim} \le_{\mathrm{sW}} \lim$. -/
theorem strongWeihrauchReducible_parallelize_lim_lim :
    StrongWeihrauchReducible limProblem.infParallel limProblem := by
  let Φ : (ℕ → ℕ) → ℕ → ℕ :=
    fun p idx ↦ p (Nat.pair idx.unpair.2.unpair.1 (Nat.pair idx.unpair.1 idx.unpair.2.unpair.2))
  have hcΦ : IsType2Computable (fun p ↦ Part.some (Φ p)) := by
    have hv := Computable.snd.comp Computable.unpair
    exact isType2Computable_precomp
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp (Computable.unpair.comp hv))
        (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.snd.comp (Computable.unpair.comp hv))))
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (Φ p), PFun.id (ℕ → ℕ), hcΦ, IsType2Computable.id,
      fun p pss hpss ⟨qs₀, hqs₀⟩ ↦ ?_⟩
  have hpss_eq : ∀ j k, pss j k = untupleStream (untupleStream p j) k := fun j k ↦ by
    have hj := (Representation.mem_seqRep_iff.mp hpss) j
    rw [limProblem_ρX] at hj
    simpa [← untupleStream_eq_unpairSeq] using (Representation.mem_seqRep_iff.mp hj) k
  let hp : ℕ → ℕ := Φ p
  let us : ℕ → ℕ → ℕ := untupleStream hp
  let ulim : ℕ → ℕ := tupleStream qs₀
  have hulim : ulim ∈ limProblem.toMultifunction us := by
    rw [mem_limProblem_toMultifunction_iff_forall_exists]; intro idx
    obtain ⟨N, hN⟩ := (mem_limProblem_toMultifunction_iff_forall_exists.mp
      (hqs₀ idx.unpair.1)) idx.unpair.2
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 : us k (Nat.pair idx.unpair.1 idx.unpair.2) = pss idx.unpair.1 k idx.unpair.2 := by
      rw [hpss_eq]; simp [us, hp, Φ]
    rw [Nat.pair_unpair] at h1; rw [h1, hN k hk]; simp [ulim]
  refine ⟨hp, Part.mem_some hp, us, ?_, ⟨ulim, hulim⟩, fun r q hqr hqrel ↦ ?_⟩
  · rw [limProblem_ρX, Representation.mem_seqRep_iff]; intro k
    simp [us, ← untupleStream_eq_unpairSeq]
  have hqr' : q = r := by simpa using hqr
  subst r
  have hq_eq : q = ulim :=
    tendsto_nhds_unique (mem_limProblem_toMultifunction_iff.mp hqrel)
      (mem_limProblem_toMultifunction_iff.mp hulim)
  subst q
  refine ⟨ulim, Part.mem_some ulim, qs₀, ?_, hqs₀⟩
  rw [Problem.infParallel_ρY, Representation.mem_seqRep_iff]; intro j; simp [ulim]

/-- Weak König's Lemma reduces strongly to the Baire-space limit operator:
$\mathrm{WKL} \le_{\mathrm{sW}} \lim$. -/
theorem strongWeihrauchReducible_wkl_lim : StrongWeihrauchReducible wklProblem limProblem :=
  strongWeihrauchReducible_wkl_parallelize_llpo.trans <|
    (strongWeihrauchReducible_llpo_lpo.trans strongWeihrauchReducible_lpo_lim).parallelize.trans
      strongWeihrauchReducible_parallelize_lim_lim

/-- Weak König's Lemma is Weihrauch reducible to the Baire-space limit operator:
$\mathrm{WKL} \le_{\mathrm{W}} \lim$. -/
theorem weihrauchReducible_wkl_lim : WeihrauchReducible wklProblem limProblem :=
  strongWeihrauchReducible_wkl_lim.weihrauchReducible

/-- Lesser Limited Omniscience reduces strongly to Weak König's Lemma:
$\mathrm{LLPO} \le_{\mathrm{sW}} \mathrm{WKL}$. -/
theorem strongWeihrauchReducible_llpo_wkl : StrongWeihrauchReducible llpoProblem wklProblem :=
  (strongWeihrauchReducible_parallelize llpoProblem).trans
    strongWeihrauchReducible_parallelize_llpo_wkl

/-- Lesser Limited Omniscience is Weihrauch reducible to Weak König's Lemma:
$\mathrm{LLPO} \le_{\mathrm{W}} \mathrm{WKL}$. -/
theorem weihrauchReducible_llpo_wkl : WeihrauchReducible llpoProblem wklProblem :=
  strongWeihrauchReducible_llpo_wkl.weihrauchReducible

/-- Topological compactness separation: Limited Omniscience is not continuously Weihrauch reducible
to Weak König's Lemma ($\mathrm{LPO} \not\le_{\mathrm{W}}^* \mathrm{WKL}$). -/
theorem not_weihrauchLe_lpo_wkl : ¬ lpoProblem.WeihrauchLe wklProblem := by
  intro hred
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchLe_iff_pointwise_isType2Continuous.mp hred
  obtain ⟨φK, hφK, rfl⟩ := isType2Continuous_iff.mp hcK
  let z0 : ℕ → ℕ := fun _ ↦ 0
  obtain ⟨hp0, hhp0, c0, hc0, ⟨X₀, hX₀⟩, hK0⟩ :=
    hpt (p := z0) (x := z0) (by simp) ⟨false, by simp [z0]⟩
  rw [wklProblem_ρX, Representation.mem_cantor_iff] at hc0; obtain ⟨_, hc0_def⟩ := hc0
  obtain ⟨hbin0, hinf0, -⟩ := mem_wklProblem_toMultifunction_iff.mp hX₀
  let interleaveZero (τ : List Bool) : List ℕ :=
    List.ofFn fun i : Fin (2 * τ.length) ↦
      bif i.val.bodd then (τ[i.val.div2]'(by rw [Nat.div2_val]; omega)).toNat else 0
  let S : Set (List Bool) :=
    {τ ∈ treeOfCantor c0 | ∀ n ≤ τ.length,
      ¬ (1 ≤ (φK (interleaveZero (τ.take n))).length ∧
          (φK (interleaveZero (τ.take n)))[0]? = some 0)}
  have hS_bin : IsBinaryTree S := isBinaryTree_iff.mpr fun u v huv ⟨hv_tree, hv_no⟩ ↦ by
    refine ⟨isBinaryTree_iff.mp hbin0 huv hv_tree, fun n hn ↦ ?_⟩
    have htake : u.take n = v.take n := by
      rcases huv with ⟨t, rfl⟩; exact (List.take_append_of_le_length hn).symm
    rw [htake]; exact hv_no n (hn.trans huv.length_le)
  have hinterleave_eq : ∀ (X : ℕ → Bool) (n : ℕ),
      interleaveZero (List.ofFn fun i : Fin n ↦ X i) =
        prefixWord (pairStream z0 fun k ↦ (X k).toNat) (2 * n) := fun X n ↦
    List.ext_getElem (by simp [interleaveZero]) fun j _ _ ↦ by
      simp only [interleaveZero, List.getElem_ofFn, getElem_prefixWord]
      cases hbodd : j.bodd <;> simp [pairStream_apply, hbodd, z0]
  have hS_paths : infinitePaths S = ∅ := by
    ext X; simp only [mem_infinitePaths_iff, Set.mem_empty_iff_false, iff_false]
    intro hX_S
    have hX_rel : X ∈ wklProblem.toMultifunction c0 :=
      mem_wklProblem_toMultifunction_iff.mpr
        ⟨hbin0, hinf0, mem_infinitePaths_iff.mpr fun n ↦ (hX_S n).1⟩
    have hX_cod : X ∈ wklProblem.ρY (fun k ↦ (X k).toNat) := by
      rw [wklProblem_ρY, Representation.mem_cantor_iff]
      exact ⟨fun k ↦ by cases X k <;> decide, funext fun k ↦ by cases X k <;> simp⟩
    obtain ⟨q, hq, b, hbq, hb_rel⟩ := hK0 hX_cod hX_rel
    have hb_false : b = false := by
      rw [mem_lpoProblem_toMultifunction_iff] at hb_rel; cases b <;> simp [z0] at hb_rel ⊢
    have hq0 : q 0 = 0 := by
      rw [hb_false, lpoProblem_ρY, Representation.mem_bool_iff] at hbq
      rcases hbq with ⟨_, h0⟩ | ⟨h, _⟩ <;> [exact h0; cases h]
    obtain ⟨hlen_q, hcyl_q⟩ := hφK.mem_evalWordMachine_iff.mp hq
    obtain ⟨m, hm⟩ := hlen_q 0
    have hm_le : m ≤ 2 * m := by omega
    have hpre_m := isPrefixMonotone_iff.mp hφK
      ((prefixWord_isPrefix_iff (p := pairStream z0 fun k ↦ (X k).toNat)).mpr hm_le)
    have hlen_2m : 1 ≤ (φK (prefixWord (pairStream z0 fun k ↦ (X k).toNat) (2 * m))).length :=
      (Nat.succ_le_of_lt hm).trans hpre_m.length_le
    have h0_2m : (φK (prefixWord (pairStream z0 fun k ↦ (X k).toNat) (2 * m)))[0]? = some 0 := by
      rw [List.getElem?_eq_getElem hlen_2m]
      have hval := PiNat.mem_wordCylinder_iff.mp (hcyl_q (2 * m)) 0 hlen_2m
      exact congrArg some (hval.symm.trans hq0)
    have hno := (hX_S m).2 m (by simp)
    rw [List.take_of_length_le (by simp), hinterleave_eq X m] at hno
    exact hno ⟨hlen_2m, h0_2m⟩
  have hS_fin : S.Finite := by
    by_contra hS_inf
    obtain ⟨X, hX⟩ := hS_bin.nonempty_infinitePaths hS_inf; rw [hS_paths] at hX; exact hX
  obtain ⟨L, hL_empty⟩ := exists_depth_no_ext_of_finite (w := []) (by
    have heq : {v ∈ S | ([] : List Bool) <+: v} = S := by ext; simp
    rwa [heq])
  have hlevel_L : ∀ τ ∈ treeOfCantor c0, τ.length = L →
      1 ≤ (φK (interleaveZero τ)).length ∧ (φK (interleaveZero τ))[0]? = some 0 := by
    intro τ hτ_tree hτ_len
    have hnot_S : τ ∉ S := by simpa using hL_empty τ (mem_allBinaryWords_iff.mpr hτ_len)
    have hnot_all : ¬ ∀ n ≤ τ.length,
        ¬ (1 ≤ (φK (interleaveZero (τ.take n))).length ∧
            (φK (interleaveZero (τ.take n)))[0]? = some 0) := fun hall ↦ hnot_S ⟨hτ_tree, hall⟩
    push Not at hnot_all; obtain ⟨n, hn_le, hlen_n, h0_n⟩ := hnot_all
    have hpre_interleave : interleaveZero (τ.take n) <+: interleaveZero τ := by
      rw [List.prefix_iff_eq_take]
      refine List.ext_getElem (by simp [interleaveZero, hn_le]) fun j _ _ ↦ ?_
      rw [List.getElem_take]; simp only [interleaveZero, List.getElem_ofFn]
      cases j.bodd <;> simp [List.getElem_take]
    have hpre_φ := isPrefixMonotone_iff.mp hφK hpre_interleave
    obtain ⟨h0_lt, h0_eq⟩ := List.getElem?_eq_some_iff.mp h0_n
    refine ⟨hlen_n.trans hpre_φ.length_le, ?_⟩
    rw [List.getElem?_eq_getElem (lt_of_lt_of_le h0_lt hpre_φ.length_le), ← hpre_φ.getElem h0_lt,
      h0_eq]
  let I_L := 2 ^ (L + 1)
  obtain ⟨M₀, hM₀⟩ := hcH.exists_cylinder_eq_of_mem hhp0 I_L
  let M := max M₀ L
  let p1 : ℕ → ℕ := fun k ↦ if k < M then 0 else 1
  have hp1_cyl : p1 ∈ PiNat.cylinder z0 M₀ := PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
    have hiM : i < M := lt_of_lt_of_le hi (le_max_left M₀ L); simp [p1, z0, hiM]
  have hp1_rel : true ∈ lpoProblem.toMultifunction p1 :=
    mem_lpoProblem_toMultifunction_iff.mpr ⟨fun _ ↦ ⟨M, by simp [p1]⟩, fun _ ↦ rfl⟩
  obtain ⟨hp1, hhp1, c1, hc1, ⟨Y, hY⟩, hK1⟩ := hpt (p := p1) (x := p1) (by simp) ⟨true, hp1_rel⟩
  rw [wklProblem_ρX, Representation.mem_cantor_iff] at hc1; obtain ⟨_, hc1_def⟩ := hc1
  obtain ⟨_, _, hY_path⟩ := mem_wklProblem_toMultifunction_iff.mp hY
  let τY : List Bool := List.ofFn fun i : Fin L ↦ Y i
  have hτY_c0 : τY ∈ treeOfCantor c0 := by
    have hτY_c1 : τY ∈ treeOfCantor c1 := (mem_infinitePaths_iff.mp hY_path) L
    rw [mem_treeOfCantor_iff] at hτY_c1 ⊢
    have hlt_I : binaryWordEquiv.symm τY < I_L := by
      simpa [I_L, τY] using binaryWordEquiv_symm_lt_powTwo τY
    rw [hc1_def] at hτY_c1; rw [hc0_def]; dsimp only at hτY_c1 ⊢
    rwa [← hM₀ p1 hp1_cyl hp1 hhp1 _ hlt_I]
  obtain ⟨_, h0_φ⟩ := hlevel_L τY hτY_c0 (by simp [τY])
  have hY_cod : Y ∈ wklProblem.ρY (fun k ↦ (Y k).toNat) := by
    rw [wklProblem_ρY, Representation.mem_cantor_iff]
    exact ⟨fun k ↦ by cases Y k <;> decide, funext fun k ↦ by cases Y k <;> simp⟩
  obtain ⟨q1, hq1, b1, hbq1, hb1_rel⟩ := hK1 hY_cod hY
  have hb1_true : b1 = true :=
    (mem_lpoProblem_toMultifunction_iff.mp hb1_rel).mpr ⟨M, by simp [p1]⟩
  have hq1_0 : q1 0 = 1 := by
    rw [hb1_true, lpoProblem_ρY, Representation.mem_bool_iff] at hbq1
    rcases hbq1 with ⟨h, _⟩ | ⟨_, h1⟩ <;> [cases h; exact h1]
  have hpfx_pair : prefixWord (pairStream p1 fun k ↦ (Y k).toNat) (2 * L) = interleaveZero τY :=
    List.ext_getElem (by simp [interleaveZero, τY]) fun j hj₁ _ ↦ by
      simp only [getElem_prefixWord, interleaveZero, List.getElem_ofFn, τY]
      have hdiv_lt : j.div2 < M := by
        have h1 : j < 2 * L := by simpa using hj₁
        exact lt_of_lt_of_le (by rw [Nat.div2_val]; omega) (le_max_right M₀ L)
      cases hbodd : j.bodd <;> simp [pairStream_apply, hbodd, p1, hdiv_lt]
  have hcyl_2L := (hφK.mem_evalWordMachine_iff.mp hq1).2 (2 * L)
  rw [hpfx_pair] at hcyl_2L
  obtain ⟨h0_lt, h0_eq⟩ := List.getElem?_eq_some_iff.mp h0_φ
  have hval := PiNat.mem_wordCylinder_iff.mp hcyl_2L 0 h0_lt; omega

/-- Limited Omniscience is not Weihrauch reducible to Weak König's Lemma:
$\mathrm{LPO} \not\le_{\mathrm{W}} \mathrm{WKL}$. -/
theorem not_weihrauchReducible_lpo_wkl : ¬ WeihrauchReducible lpoProblem wklProblem :=
  fun h ↦ not_weihrauchLe_lpo_wkl h.weihrauchLe

/-- Limited Omniscience is not Weihrauch reducible to Lesser Limited Omniscience:
$\mathrm{LPO} \not\le_{\mathrm{W}} \mathrm{LLPO}$. -/
theorem not_weihrauchReducible_lpo_llpo : ¬ WeihrauchReducible lpoProblem llpoProblem :=
  fun h ↦ not_weihrauchReducible_lpo_wkl (h.trans weihrauchReducible_llpo_wkl)

/-- Recursion-theoretic halting separation: the Baire-space limit operator is not Weihrauch
reducible to Limited Omniscience ($\lim \not\le_{\mathrm{W}} \mathrm{LPO}$). -/
theorem not_weihrauchReducible_lim_lpo : ¬ WeihrauchReducible limProblem lpoProblem := by
  intro hred
  obtain ⟨_, K, _, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  obtain ⟨A, -, hA_not_comp, a, ha_comp, -, ha_range⟩ :=
    exists_computable_injective_not_computablePred_range
  let ps : ℕ → ℕ → ℕ := fun k e ↦ ((List.range (k + 1)).any fun j ↦ decide (a j = e)).toNat
  have hps_comp : Computable₂ ps := by
    have htest : Computable fun q : (ℕ × ℕ) × ℕ ↦ decide (a q.2 = q.1.2) :=
      Primrec.eq.decide.to_comp.comp (ha_comp.comp Computable.snd)
        (Computable.snd.comp Computable.fst)
    exact (primrec_bool_toNat.to_comp.comp (computable_list_any
      (Primrec.list_range.to_comp.comp (Computable.succ.comp Computable.fst)) htest.to₂)).to₂
  let p : ℕ → ℕ := tupleStream ps
  have hp_comp : Computable p := computable_tupleStream hps_comp
  have hps_mem : ps ∈ limProblem.ρX p := by
    rw [limProblem_ρX, Representation.mem_seqRep_iff]; intro k; simp [p]
  classical
  let qA : ℕ → ℕ := fun e ↦ (decide (e ∈ A)).toNat
  have hqA_lim : qA ∈ limProblem.toMultifunction ps := by
    rw [mem_limProblem_toMultifunction_iff_forall_exists]; intro e
    by_cases he : e ∈ A
    · obtain ⟨j₀, hj₀⟩ : e ∈ Set.range a := ha_range ▸ he
      refine ⟨j₀, fun k hk ↦ ?_⟩
      have hany : ((List.range (k + 1)).any fun j ↦ decide (a j = e)) = true :=
        List.any_eq_true.mpr ⟨j₀, List.mem_range.mpr (by omega), decide_eq_true hj₀⟩
      simp [ps, qA, he, hany]
    · refine ⟨0, fun k _ ↦ ?_⟩
      have hany : ((List.range (k + 1)).any fun j ↦ decide (a j = e)) = false :=
        Bool.eq_false_iff.mpr fun htrue ↦
          let ⟨j, _, hje⟩ := List.any_eq_true.mp htrue
          he (ha_range ▸ ⟨j, of_decide_eq_true hje⟩)
      simp [ps, qA, he, hany]
  obtain ⟨_, _, u, _, -, hK⟩ := hpt hps_mem ⟨qA, hqA_lim⟩
  let b : Bool := decide (∃ n : ℕ, u n ≠ 0)
  let r : ℕ → ℕ := fun _ ↦ b.toNat
  have hbr : b ∈ lpoProblem.ρY r := by rw [lpoProblem_ρY]; cases hb : b <;> simp [r, hb]
  obtain ⟨q, hq, y, hyq, hy_rel⟩ := hK hbr (by simp [b])
  have hy_eq_q : y = q := by simpa using hyq
  have hy_eq_qA : y = qA :=
    tendsto_nhds_unique (mem_limProblem_toMultifunction_iff.mp hy_rel)
      (mem_limProblem_toMultifunction_iff.mp hqA_lim)
  have hqA_comp : Computable qA := hy_eq_qA ▸ hy_eq_q ▸
    hcK.computable_of_mem (computable_pairStream hp_comp (Computable.const b.toNat)) hq
  refine hA_not_comp ((Computable.computablePred
    (Primrec.eq.decide.to_comp.comp hqA_comp (Computable.const 1))).of_eq fun e ↦ ?_)
  by_cases he : e ∈ A <;> simp [qA, he]

/-- The Baire-space limit operator is not Weihrauch reducible to Weak König's Lemma:
$\lim \not\le_{\mathrm{W}} \mathrm{WKL}$. -/
theorem not_weihrauchReducible_lim_wkl : ¬ WeihrauchReducible limProblem wklProblem :=
  fun h ↦ not_weihrauchReducible_lpo_wkl (weihrauchReducible_lpo_lim.trans h)

/-- The identity problem on Baire space is Weihrauch reducible to Lesser Limited Omniscience:
$\mathrm{id}_{\mathbb{N}^\mathbb{N}} \le_{\mathrm{W}} \mathrm{LLPO}$. -/
theorem weihrauchReducible_id_llpo : WeihrauchReducible Problem.idBaire llpoProblem := by
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨fun _ ↦ Part.some (fun _ ↦ 0), fun pr ↦ Part.some (fstStream pr),
      IsType2Computable.const (Computable.const 0), isType2Computable_fstStream,
      fun p x hxp _ ↦ ?_⟩
  have hxp' : x = p := by simpa using hxp
  subst x
  exact ⟨fun _ ↦ 0, Part.mem_some _, fun _ ↦ 0, by simp,
    ⟨false, by simp⟩, fun _ _ _ _ ↦ ⟨p, by simp, p, by simp, by simp⟩⟩

private lemma singleOne_isAtMostOneNonzero (idx : ℕ) :
    IsAtMostOneNonzero (fun n : ℕ ↦ if n = idx then 1 else 0) :=
  isAtMostOneNonzero_iff.mpr fun m n hm hn ↦ by
    by_cases hm' : m = idx
    · by_cases hn' : n = idx <;> [exact hm'.trans hn'.symm; simp [hn'] at hn]
    · simp [hm'] at hm

private lemma singleOne_mem_llpo_iff (N : ℕ) (i b : Bool) :
    b ∈ llpoProblem.toMultifunction (fun n : ℕ ↦ if n = 2 * N + (!i).toNat then 1 else 0) ↔
      b = i := by
  have hdom := singleOne_isAtMostOneNonzero (2 * N + (!i).toNat)
  cases b <;> cases i
  · simp only [Bool.not_false, Bool.toNat_true, false_mem_llpoProblem_toMultifunction_iff, iff_true]
    refine ⟨hdom, fun k ↦ ?_⟩; have hne : 2 * k ≠ 2 * N + 1 := by omega
    simp [hne]
  · simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero,
      false_mem_llpoProblem_toMultifunction_iff, Bool.false_eq_true, iff_false, not_and, not_forall]
    exact fun _ ↦ ⟨N, by simp⟩
  · simp only [Bool.not_false, Bool.toNat_true, true_mem_llpoProblem_toMultifunction_iff,
      Bool.true_eq_false, iff_false, not_and, not_forall]
    exact fun _ ↦ ⟨N, by simp⟩
  · simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero,
      true_mem_llpoProblem_toMultifunction_iff, iff_true]
    refine ⟨hdom, fun k ↦ ?_⟩; have hne : 2 * k + 1 ≠ 2 * N := by omega
    simp [hne]

/-- Lesser Limited Omniscience is not continuously Weihrauch reducible to the identity problem on
Baire space ($\mathrm{LLPO} \not\le_{\mathrm{W}}^* \mathrm{id}_{\mathbb{N}^\mathbb{N}}$). -/
theorem not_weihrauchLe_llpo_id : ¬ llpoProblem.WeihrauchLe Problem.idBaire := by
  intro hred
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchLe_iff_pointwise_isType2Continuous.mp hred
  let z0 : ℕ → ℕ := fun _ ↦ 0
  obtain ⟨hp0, hhp0, u0, hu0, -, hK0⟩ := hpt (p := z0) (x := z0) (by simp) ⟨false, by simp [z0]⟩
  have hu0_eq : u0 = hp0 := by simpa using hu0
  subst u0
  obtain ⟨q0, hq0, b, hbq0, _⟩ := hK0 (r := hp0) (w := hp0) (by simp) (by simp)
  obtain ⟨mK, hmK⟩ := hcK.exists_cylinder_eq_of_mem hq0 1
  obtain ⟨mH, hmH⟩ := hcH.exists_cylinder_eq_of_mem hhp0 mK
  let N := max mK mH + 1
  let p' : ℕ → ℕ := fun n ↦ if n = 2 * N + b.toNat then 1 else 0
  have hp'_ne : (llpoProblem.toMultifunction p').Nonempty := by
    rw [← Multifunction.mem_dom_iff, ← Problem.dom_eq, llpoProblem_dom]
    exact singleOne_isAtMostOneNonzero _
  obtain ⟨hp', hhp', u', hu', -, hK'⟩ := hpt (p := p') (x := p') (by simp) hp'_ne
  have hu'_eq : u' = hp' := by simpa using hu'
  subst u'
  have hp'_cyl_H : p' ∈ PiNat.cylinder z0 mH := PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
    have hne : i ≠ 2 * N + b.toNat := by omega
    simp [p', z0, hne]
  have hp'_cyl_K : p' ∈ PiNat.cylinder z0 mK := PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
    have hne : i ≠ 2 * N + b.toNat := by omega
    simp [p', z0, hne]
  have hpair_cyl := pairStream_mem_cylinder hp'_cyl_K
    (PiNat.mem_cylinder_iff.mpr (hmH p' hp'_cyl_H hp' hhp'))
  obtain ⟨q', hq', b', hbq', hb'_rel⟩ := hK' (r := hp') (w := hp') (by simp) (by simp)
  have hq'_0 : q' 0 = q0 0 := hmK (pairStream p' hp') hpair_cyl q' hq' 0 Nat.zero_lt_one
  have hb'_eq : b' = b := by
    rw [llpoProblem_ρY, Representation.mem_bool_iff] at hbq0 hbq'
    rcases hbq0 with ⟨hb0, _⟩ | ⟨hb1, _⟩ <;> rcases hbq' with ⟨hb'0, _⟩ | ⟨hb'1, _⟩ <;>
      [exact hb'0.trans hb0.symm; omega; omega; exact hb'1.trans hb1.symm]
  subst b'
  cases b
  · have heven := (false_mem_llpoProblem_toMultifunction_iff.mp hb'_rel).2 N; simp [p'] at heven
  · have hodd := (true_mem_llpoProblem_toMultifunction_iff.mp hb'_rel).2 N; simp [p'] at hodd

/-- Lesser Limited Omniscience is not Weihrauch reducible to the identity problem on Baire space:
$\mathrm{LLPO} \not\le_{\mathrm{W}} \mathrm{id}_{\mathbb{N}^\mathbb{N}}$. -/
theorem not_weihrauchReducible_llpo_id : ¬ WeihrauchReducible llpoProblem Problem.idBaire :=
  fun h ↦ not_weihrauchLe_llpo_id h.weihrauchLe

private theorem strongWeihrauchReducible_llpo2_parallelize_llpo :
    StrongWeihrauchReducible (llpoProblem.prod llpoProblem) llpoProblem.infParallel := by
  let f : ℕ → ℕ := fun idx ↦
    bif decide (idx.unpair.1 = 0) then 2 * idx.unpair.2 + 1
    else bif decide (idx.unpair.1 = 1) then 2 * idx.unpair.2 + 2 else 0
  have hcf : Computable f := by
    have hu := Computable.fst.comp Computable.unpair
    have hv := Computable.snd.comp Computable.unpair
    exact Computable.cond (Primrec.eq.decide.to_comp.comp hu (Computable.const 0))
      (Primrec.nat_double_succ.to_comp.comp hv)
      (Computable.cond (Primrec.eq.decide.to_comp.comp hu (Computable.const 1))
        (Computable.succ.comp (Primrec.nat_double_succ.to_comp.comp hv)) (Computable.const 0))
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun p ↦ (Part.some (prependTag 0 p)).bind fun q ↦ Part.some fun idx ↦ q (f idx)
  let K : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun r ↦ (Part.some (untupleStream r 0)).bind fun r₀ ↦
      (Part.some (untupleStream r 1)).map fun r₁ ↦ pairStream r₀ r₁
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨H, K, (isType2Computable_precomp hcf).comp (isType2Computable_prependTag 0),
      (isType2Computable_untupleStream 0).pair (isType2Computable_untupleStream 1),
      fun p z hzp ⟨bb₀, hbb₀⟩ ↦ ?_⟩
  obtain ⟨hz1, hz2⟩ := Representation.mem_prod_iff.mp hzp
  have hz1_eq : z.1 = fstStream p := by simpa [← fstStream_eq_evenSubseq] using hz1
  have hz2_eq : z.2 = sndStream p := by simpa [← sndStream_eq_oddSubseq] using hz2
  let hp : ℕ → ℕ := fun idx ↦ prependTag 0 p (f idx)
  let us : ℕ → ℕ → ℕ := untupleStream hp
  have hus0 : us 0 = z.1 := by ext n; simp [us, hp, f, hz1_eq]
  have hus1 : us 1 = z.2 := by ext n; simp [us, hp, f, hz2_eq]
  have hus_ge : ∀ k ≥ 2, us k = fun _ ↦ 0 := fun k hk ↦ funext fun n ↦ by
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    simp [us, hp, f, hk0, hk1]
  let ys₀ : ℕ → Bool := fun k ↦ if k = 0 then bb₀.1 else if k = 1 then bb₀.2 else false
  have hys₀ : ys₀ ∈ llpoProblem.infParallel.toMultifunction us := fun k ↦ by
    rcases k with _ | _ | k
    · simpa [ys₀, hus0] using hbb₀.1
    · simpa [ys₀, hus1] using hbb₀.2
    · rw [hus_ge (k + 2) (by omega)]; simp [ys₀]
  refine ⟨hp, Part.mem_bind_iff.mpr ⟨prependTag 0 p, Part.mem_some _, Part.mem_some _⟩, us, ?_,
    ⟨ys₀, hys₀⟩, fun r ys hysr hys_rel ↦ ?_⟩
  · rw [Problem.infParallel_ρX, Representation.mem_seqRep_iff]; intro k
    simp [us, ← untupleStream_eq_unpairSeq]
  rw [Problem.infParallel_ρY, Representation.mem_seqRep_iff] at hysr
  refine ⟨pairStream (untupleStream r 0) (untupleStream r 1),
    Part.mem_bind_iff.mpr ⟨_, Part.mem_some _, (Part.mem_map_iff _).mpr ⟨_, Part.mem_some _, rfl⟩⟩,
    (ys 0, ys 1), ?_, hus0 ▸ hys_rel 0, hus1 ▸ hys_rel 1⟩
  rw [Problem.prod_ρY, Representation.mem_prod_iff, evenSubseq_pairStream, oddSubseq_pairStream]
  exact ⟨by simpa [← untupleStream_eq_unpairSeq] using hysr 0,
    by simpa [← untupleStream_eq_unpairSeq] using hysr 1⟩

private theorem not_weihrauchLe_llpo2_llpo :
    ¬ (llpoProblem.prod llpoProblem).WeihrauchLe llpoProblem := by
  intro hred
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchLe_iff_pointwise_isType2Continuous.mp hred
  let z0 : ℕ → ℕ := fun _ ↦ 0
  have hz0_dom : (z0, z0) ∈ (llpoProblem.prod llpoProblem).ρX z0 := by
    rw [Problem.prod_ρX, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
      ← sndStream_eq_oddSubseq]
    have hf : fstStream z0 = z0 := by ext; simp [z0]
    have hs : sndStream z0 = z0 := by ext; simp [z0]
    simp [hf, hs]
  obtain ⟨r0, hr0, u0, hu0, ⟨b_u0, hb_u0⟩, hK0⟩ :=
    hpt hz0_dom ⟨(false, false), by simp [z0]⟩
  have hu0_eq : u0 = r0 := by simpa using hu0
  subst r0
  have hu0_dom : IsAtMostOneNonzero u0 := by
    cases b_u0 <;> [exact (false_mem_llpoProblem_toMultifunction_iff.mp hb_u0).1;
      exact (true_mem_llpoProblem_toMultifunction_iff.mp hb_u0).1]
  let bStream (b : Bool) : ℕ → ℕ := fun _ ↦ b.toNat
  have hb_cod : ∀ b : Bool, b ∈ llpoProblem.ρY (bStream b) := fun b ↦ by
    cases b <;> simp [bStream]
  classical
  have hex_b : ∀ b : Bool, ∃ (π : Bool × Bool) (Nb : ℕ), b ∈ llpoProblem.toMultifunction u0 →
      ∀ pr ∈ PiNat.cylinder (pairStream z0 (bStream b)) Nb,
        ∀ q' ∈ K pr, π ∈ (llpoProblem.prod llpoProblem).ρY q' := fun b ↦ by
    by_cases hb : b ∈ llpoProblem.toMultifunction u0
    · obtain ⟨q0, hq0, π, hπq0, _⟩ := hK0 (hb_cod b) hb
      obtain ⟨Nb, hNb⟩ := hcK.exists_cylinder_eq_of_mem hq0 2
      refine ⟨π, Nb, fun _ pr hpr q' hq' ↦ ?_⟩
      have h0 : fstStream q' 0 = fstStream q0 0 := by
        rw [fstStream_apply, fstStream_apply]; exact hNb pr hpr q' hq' 0 (by omega)
      have h1 : sndStream q' 0 = sndStream q0 0 := by
        rw [sndStream_apply, sndStream_apply]; exact hNb pr hpr q' hq' 1 (by omega)
      rw [Problem.prod_ρY, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
        ← sndStream_eq_oddSubseq] at hπq0 ⊢
      obtain ⟨hπ1, hπ2⟩ := hπq0
      exact ⟨by rw [llpoProblem_ρY, Representation.mem_bool_iff] at hπ1 ⊢; rwa [h0],
        by rw [llpoProblem_ρY, Representation.mem_bool_iff] at hπ2 ⊢; rwa [h1]⟩
    · exact ⟨(false, false), 0, fun hb' ↦ (hb hb').elim⟩
  obtain ⟨πF, NF, hNF⟩ := hex_b false; obtain ⟨πT, NT, hNT⟩ := hex_b true
  have hex_M₀ : ∃ M₀ : ℕ, ∀ p ∈ PiNat.cylinder z0 M₀, ∀ hp ∈ H p,
      IsAtMostOneNonzero hp →
        llpoProblem.toMultifunction hp ⊆ llpoProblem.toMultifunction u0 := by
    by_cases hzero : ∀ n : ℕ, u0 n = 0
    · refine ⟨0, fun _ _ _ _ _ b _ ↦ ?_⟩
      cases b
      · exact false_mem_llpoProblem_toMultifunction_iff.mpr ⟨hu0_dom, fun k ↦ hzero (2 * k)⟩
      · exact true_mem_llpoProblem_toMultifunction_iff.mpr ⟨hu0_dom, fun k ↦ hzero (2 * k + 1)⟩
    · push Not at hzero; obtain ⟨n₀, hn₀⟩ := hzero
      obtain ⟨M₀, hM₀⟩ := hcH.exists_cylinder_eq_of_mem hr0 (n₀ + 1)
      refine ⟨M₀, fun p hp_cyl hp hhp _ b hb ↦ ?_⟩
      have hhp_n₀ : hp n₀ ≠ 0 := hM₀ p hp_cyl hp hhp n₀ (Nat.lt_succ_self n₀) ▸ hn₀
      cases b
      · have heven_hp := (false_mem_llpoProblem_toMultifunction_iff.mp hb).2
        refine false_mem_llpoProblem_toMultifunction_iff.mpr ⟨hu0_dom, fun k ↦ ?_⟩
        by_contra hk; exact hhp_n₀ (isAtMostOneNonzero_iff.mp hu0_dom hk hn₀ ▸ heven_hp k)
      · have hodd_hp := (true_mem_llpoProblem_toMultifunction_iff.mp hb).2
        refine true_mem_llpoProblem_toMultifunction_iff.mpr ⟨hu0_dom, fun k ↦ ?_⟩
        by_contra hk; exact hhp_n₀ (isAtMostOneNonzero_iff.mp hu0_dom hk hn₀ ▸ hodd_hp k)
  obtain ⟨M₀, hM₀⟩ := hex_M₀
  let N := max M₀ (max NF NT) + 1
  have hcard :
      ({πF, πT} : Finset (Bool × Bool)).card < (Finset.univ : Finset (Bool × Bool)).card := by
    have hle : ({πF, πT} : Finset (Bool × Bool)).card ≤ 2 := Finset.card_le_two
    have huniv : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    omega
  obtain ⟨⟨i₁, i₂⟩, -, hnot_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_mem
  let p₁ : ℕ → ℕ := fun n ↦ if n = 2 * N + (!i₁).toNat then 1 else 0
  let p₂ : ℕ → ℕ := fun n ↦ if n = 2 * N + (!i₂).toNat then 1 else 0
  let zStream : ℕ → ℕ := pairStream p₁ p₂
  have hz_dom : (p₁, p₂) ∈ (llpoProblem.prod llpoProblem).ρX zStream := by
    rw [Problem.prod_ρX, Representation.mem_prod_iff]
    simp [zStream]
  have hz_rel : (i₁, i₂) ∈ (llpoProblem.prod llpoProblem).toMultifunction (p₁, p₂) :=
    ⟨(singleOne_mem_llpo_iff N i₁ i₁).mpr rfl, (singleOne_mem_llpo_iff N i₂ i₂).mpr rfl⟩
  obtain ⟨hp, hhp, u, hu, ⟨b₀, hb₀⟩, hK⟩ := hpt hz_dom ⟨(i₁, i₂), hz_rel⟩
  have hu_eq : u = hp := by simpa using hu
  subst hp
  have hu_dom : IsAtMostOneNonzero u := by
    cases b₀ <;> [exact (false_mem_llpoProblem_toMultifunction_iff.mp hb₀).1;
      exact (true_mem_llpoProblem_toMultifunction_iff.mp hb₀).1]
  have hz_zero : ∀ idx < 4 * N, zStream idx = 0 := fun idx hidx ↦ by
    have hdiv : idx.div2 < 2 * N := by rw [Nat.div2_val]; omega
    cases hbodd : idx.bodd
    · have hne1 : idx.div2 ≠ 2 * N + (!i₁).toNat := by omega
      simp [zStream, pairStream_apply, hbodd, p₁, hne1]
    · have hne2 : idx.div2 ≠ 2 * N + (!i₂).toNat := by omega
      simp [zStream, pairStream_apply, hbodd, p₂, hne2]
  have hb₀_u0 : b₀ ∈ llpoProblem.toMultifunction u0 :=
    hM₀ zStream (PiNat.mem_cylinder_iff.mpr fun idx hidx ↦ hz_zero idx (by omega)) u hhp hu_dom hb₀
  obtain ⟨q, hq, bb, hbb_q, hbb_rel⟩ := hK (hb_cod b₀) hb₀
  have hbb_eq : bb = (i₁, i₂) :=
    Prod.ext ((singleOne_mem_llpo_iff N i₁ bb.1).mp hbb_rel.1)
      ((singleOne_mem_llpo_iff N i₂ bb.2).mp hbb_rel.2)
  subst bb
  cases b₀
  · have hpr_cyl := pairStream_mem_cylinder
      (PiNat.mem_cylinder_iff.mpr fun idx hidx ↦ hz_zero idx (by omega))
      (PiNat.self_mem_cylinder (bStream false) NF)
    exact hnot_mem.1 (Part.mem_unique hbb_q (hNF hb₀_u0 _ hpr_cyl q hq))
  · have hpr_cyl := pairStream_mem_cylinder
      (PiNat.mem_cylinder_iff.mpr fun idx hidx ↦ hz_zero idx (by omega))
      (PiNat.self_mem_cylinder (bStream true) NT)
    exact hnot_mem.2 (Part.mem_unique hbb_q (hNT hb₀_u0 _ hpr_cyl q hq))

/-- Cardinality separation against two-valued choice: Weak König's Lemma is not continuously
Weihrauch reducible to Lesser Limited Omniscience
($\mathrm{WKL} \not\le_{\mathrm{W}}^* \mathrm{LLPO}$). -/
theorem not_weihrauchLe_wkl_llpo : ¬ wklProblem.WeihrauchLe llpoProblem := fun hred ↦
  not_weihrauchLe_llpo2_llpo <|
    (strongWeihrauchReducible_llpo2_parallelize_llpo.trans
      strongWeihrauchReducible_parallelize_llpo_wkl).weihrauchReducible.weihrauchLe.trans hred

/-- Weak König's Lemma is not Weihrauch reducible to Lesser Limited Omniscience:
$\mathrm{WKL} \not\le_{\mathrm{W}} \mathrm{LLPO}$. -/
theorem not_weihrauchReducible_wkl_llpo : ¬ WeihrauchReducible wklProblem llpoProblem :=
  fun h ↦ not_weihrauchLe_wkl_llpo h.weihrauchLe

/-- Strict Weihrauch separation $\mathrm{id}_{\mathbb{N}^\mathbb{N}} <_{\mathrm{W}} \mathrm{LLPO}$.
-/
theorem weihrauchStrictLt_id_llpo : WeihrauchStrictLt Problem.idBaire llpoProblem :=
  ⟨weihrauchReducible_id_llpo, not_weihrauchReducible_llpo_id⟩

/-- Strict Weihrauch separation $\mathrm{LLPO} <_{\mathrm{W}} \mathrm{LPO}$. -/
theorem weihrauchStrictLt_llpo_lpo : WeihrauchStrictLt llpoProblem lpoProblem :=
  ⟨weihrauchReducible_llpo_lpo, not_weihrauchReducible_lpo_llpo⟩

/-- Strict Weihrauch separation $\mathrm{LPO} <_{\mathrm{W}} \lim$. -/
theorem weihrauchStrictLt_lpo_lim : WeihrauchStrictLt lpoProblem limProblem :=
  ⟨weihrauchReducible_lpo_lim, not_weihrauchReducible_lim_lpo⟩

/-- Strict Weihrauch separation $\mathrm{LLPO} <_{\mathrm{W}} \mathrm{WKL}$. -/
theorem weihrauchStrictLt_llpo_wkl : WeihrauchStrictLt llpoProblem wklProblem :=
  ⟨weihrauchReducible_llpo_wkl, not_weihrauchReducible_wkl_llpo⟩

/-- Strict Weihrauch separation $\mathrm{WKL} <_{\mathrm{W}} \lim$. -/
theorem weihrauchStrictLt_wkl_lim : WeihrauchStrictLt wklProblem limProblem :=
  ⟨weihrauchReducible_wkl_lim, not_weihrauchReducible_lim_wkl⟩

/-- Strict inequality `Problem.idBaire.degree < llpoProblem.degree` in `WeihrauchDegree`. -/
theorem idBaire_degree_lt_llpoProblem_degree :
    Problem.idBaire.degree < llpoProblem.degree :=
  Problem.degree_lt_degree_iff.mpr weihrauchStrictLt_id_llpo

/-- Strict inequality `llpoProblem.degree < lpoProblem.degree` in `WeihrauchDegree`. -/
theorem llpoProblem_degree_lt_lpoProblem_degree :
    llpoProblem.degree < lpoProblem.degree :=
  Problem.degree_lt_degree_iff.mpr weihrauchStrictLt_llpo_lpo

/-- Strict inequality `lpoProblem.degree < limProblem.degree` in `WeihrauchDegree`. -/
theorem lpoProblem_degree_lt_limProblem_degree :
    lpoProblem.degree < limProblem.degree :=
  Problem.degree_lt_degree_iff.mpr weihrauchStrictLt_lpo_lim

/-- Strict inequality `llpoProblem.degree < wklProblem.degree` in `WeihrauchDegree`. -/
theorem llpoProblem_degree_lt_wklProblem_degree :
    llpoProblem.degree < wklProblem.degree :=
  Problem.degree_lt_degree_iff.mpr weihrauchStrictLt_llpo_wkl

/-- Strict inequality `wklProblem.degree < limProblem.degree` in `WeihrauchDegree`. -/
theorem wklProblem_degree_lt_limProblem_degree :
    wklProblem.degree < limProblem.degree :=
  Problem.degree_lt_degree_iff.mpr weihrauchStrictLt_wkl_lim

end Hierarchy

end Computability
