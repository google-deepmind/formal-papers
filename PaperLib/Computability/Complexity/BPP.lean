module

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.KarpReduction.Simulation
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Halting.Completeness
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

import all PaperLib.Computability.Complexity.KarpReduction.Simulation
import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Bounded-Error Probabilistic Polynomial Time ($\mathrm{BPP}$) and $\mathrm{NP}$ Collapse

Formalizes the bounded-error probabilistic polynomial-time complexity class `Computability.InBPP`
over finite-alphabet multi-stack Turing machine encodings (`Turing.FinTM2`), proves its real
two-thirds / one-third probability characterization, deterministic inclusion $\mathrm{P} \subseteq
\mathrm{BPP}$ (`Computability.InP.inBPP`), closure under set complement
(`Computability.InBPP.compl`), downward closure under polynomial-time many-one (Karp) reductions
(`Computability.InBPP.of_manyOneReducible`) via coin-tape truncation and uniform suffix fiber
counting, recursion-theoretic decidability (`Computability.InBPP.computablePred_encodeNat`), and
defines the canonical complexity hypothesis `Computability.NPSubsetBPP`
($\mathrm{NP} \subseteq \mathrm{BPP}$) together with its unconditional Cook--Levin 3-SAT collapse
equivalence `Computability.npSubsetBPP_iff_threeSATLanguage_inBPP`.

## Main declarations

- **Bounded-error polynomial-time class**:
  `Computability.acceptCoinFinset`, `Computability.InBPP`, `Computability.inBPP_def`,
  `Computability.inBPP_iff`, `Computability.inBPP_iff_real_prob`.
- **Closure & inclusion laws**:
  `Computability.InP.inBPP`, `Computability.InBPP.empty`, `Computability.InBPP.univ`,
  `Computability.InBPP.compl`, `Computability.computableInPolyTime_list_take`,
  `Computability.InBPP.of_manyOneReducible`.
- **Canonical $\mathrm{NP} \subseteq \mathrm{BPP}$ conjecture & Cook--Levin equivalence**:
  `Computability.NPSubsetBPP`, `Computability.npSubsetBPP_def`, `Computability.npSubsetBPP_iff`,
  `Computability.npSubsetBPP_iff_threeSATLanguage_inBPP`,
  `Computability.npSubsetBPP_of_threeSAT_reducible_inBPP`,
  `Computability.IsNPHard.inBPP_of_inNP`,
  `Computability.IsNPComplete.inBPP_iff_npSubsetBPP_threeSAT`.
- **Recursion-theoretic computability & non-vacuity witnesses**:
  `Computability.inBPP_isSquare_unary`, `Computability.inBPP_even_encodeNat`,
  `Computability.InBPP.computablePred_encodeNat`,
  `Computability.not_inBPP_diagonalHalting_encodeNat`,
  `Computability.exists_inBPP_and_not_inBPP`.
-/

@[expose] public section

namespace Computability

open Turing

/-! ### Section 1: Definition and Real-Probability Characterization of `InBPP` -/

/-- The finite set of length-`m` fair binary coin tapes `coins : Fin m → Bool` on which a
randomized verifier `V : α × List Bool → Bool` accepts input `x : α`. -/
def acceptCoinFinset {α : Type} (V : α × List Bool → Bool) (x : α) (m : ℕ) :
    Finset (Fin m → Bool) :=
  Finset.univ.filter fun coins : Fin m → Bool ↦ V (x, List.ofFn coins) = true

lemma acceptCoinFinset_def {α : Type} (V : α × List Bool → Bool) (x : α) (m : ℕ) :
    acceptCoinFinset V x m =
      Finset.univ.filter (fun coins : Fin m → Bool ↦ V (x, List.ofFn coins) = true) := rfl

@[simp, grind =]
lemma mem_acceptCoinFinset {α : Type} {V : α × List Bool → Bool} {x : α} {m : ℕ}
    {coins : Fin m → Bool} :
    coins ∈ acceptCoinFinset V x m ↔ V (x, List.ofFn coins) = true := by
  simp [acceptCoinFinset]

/-- Bounded-error probabilistic polynomial-time decision class ($\mathrm{BPP}_{e_\alpha}$):
`L : Set α` belongs to `InBPP ea` if there exist a coin-bound polynomial `r : Polynomial ℕ` and a
deterministic polynomial-time machine `V : α × List Bool → Bool` (under `encodeProdList ea id`)
such that for every `x : α`, over uniformly random `coins : Fin (r.eval (ea x).length) → Bool`,
`V (x, List.ofFn coins) = true` holds with probability at least `2 / 3` when `x ∈ L` and at most
`1 / 3` when `x ∉ L`. -/
def InBPP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (r : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V ∧
      ∀ x : α,
        let m := r.eval (ea x).length
        (x ∈ L → 2 * 2 ^ m ≤ 3 * (acceptCoinFinset V x m).card) ∧
        (x ∉ L → 3 * (acceptCoinFinset V x m).card ≤ 2 ^ m)

/-- Definitional unfolding of `Computability.InBPP`. -/
lemma inBPP_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    InBPP ea L =
      (∃ (r : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V ∧
          ∀ x : α,
            let m := r.eval (ea x).length
            (x ∈ L → 2 * 2 ^ m ≤ 3 * (acceptCoinFinset V x m).card) ∧
            (x ∉ L → 3 * (acceptCoinFinset V x m).card ≤ 2 ^ m)) := rfl

/-- Equivalence characterization of `Computability.InBPP`. -/
@[simp, grind =]
lemma inBPP_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InBPP ea L ↔
      ∃ (r : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V ∧
          ∀ x : α,
            let m := r.eval (ea x).length
            (x ∈ L → 2 * 2 ^ m ≤ 3 * (acceptCoinFinset V x m).card) ∧
            (x ∉ L → 3 * (acceptCoinFinset V x m).card ≤ 2 ^ m) := Iff.rfl

/-- Real-valued uniform coin-probability characterization of `InBPP ea L` with completeness `≥ 2/3`
and soundness `≤ 1/3`. -/
theorem inBPP_iff_real_prob {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InBPP ea L ↔
      ∃ (r : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool V ∧
          ∀ x : α,
            let m := r.eval (ea x).length
            (x ∈ L → (2 : ℝ) / 3 ≤ ((acceptCoinFinset V x m).card : ℝ) / (2 : ℝ) ^ m) ∧
            (x ∉ L → ((acceptCoinFinset V x m).card : ℝ) / (2 : ℝ) ^ m ≤ (1 : ℝ) / 3) := by
  rw [inBPP_iff]
  refine ⟨fun ⟨r, V, hVP, hVL⟩ ↦ ⟨r, V, hVP, fun x ↦ ?_⟩,
    fun ⟨r, V, hVP, hVL⟩ ↦ ⟨r, V, hVP, fun x ↦ ?_⟩⟩
  · dsimp only
    set m := r.eval (ea x).length
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    obtain ⟨hyes, hno⟩ := hVL x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) h2pos]
      have hcast : ((2 * 2 ^ m : ℕ) : ℝ) ≤ ((3 * (acceptCoinFinset V x m).card : ℕ) : ℝ) := by
        exact_mod_cast hyes hx
      push_cast at hcast; linarith
    · rw [div_le_div_iff₀ h2pos (by norm_num)]
      have hcast : ((3 * (acceptCoinFinset V x m).card : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast hno hx
      push_cast at hcast; linarith
  · dsimp only
    set m := r.eval (ea x).length
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    obtain ⟨hyes, hno⟩ := hVL x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hreal := (div_le_div_iff₀ (by norm_num) h2pos).mp (hyes hx)
      have hcast : ((2 * 2 ^ m : ℕ) : ℝ) ≤ ((3 * (acceptCoinFinset V x m).card : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    · have hreal := (div_le_div_iff₀ h2pos (by norm_num)).mp (hno hx)
      have hcast : ((3 * (acceptCoinFinset V x m).card : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast

/-! ### Section 2: Closure Properties (`P ⊆ BPP`, Complement, and Karp Reductions) -/

/-- Every deterministic polynomial-time language belongs to `InBPP` ($\mathrm{P} \subseteq
\mathrm{BPP}$). -/
theorem InP.inBPP {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : InBPP ea L := by
  rcases inP_iff.mp hL with ⟨d, hdL, hdP⟩
  rcases computableInPolyTime_iff.mp hdP with ⟨Md⟩
  let _ := Md.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Md.inputAlphabet
  refine inBPP_iff.mpr ⟨0, d ∘ Prod.fst,
    computableInPolyTime_iff.mpr
      ⟨(fstComputableInPolyTime ea (id : List Bool → List Bool)).comp Md⟩,
    fun x ↦ ?_⟩
  dsimp only
  rw [Polynomial.eval_zero, pow_zero]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hdt : d x = true := (hdL x).mp hx
    have huniv : acceptCoinFinset (d ∘ Prod.fst) x 0 = Finset.univ := by
      ext coins; simp [acceptCoinFinset, hdt]
    rw [huniv]; simp
  · have hdf : d x = false := Bool.eq_false_iff.mpr (mt (hdL x).mpr hx)
    have hemp : acceptCoinFinset (d ∘ Prod.fst) x 0 = ∅ := by
      ext coins; simp [acceptCoinFinset, hdf]
    rw [hemp]; simp

/-- The empty language belongs to `InBPP ea` over any finite alphabet `αΓ`. -/
theorem InBPP.empty {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : InBPP ea (∅ : Set α) :=
  (InP.empty ea).inBPP

/-- The universal language belongs to `InBPP ea` over any finite alphabet `αΓ`. -/
theorem InBPP.univ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : InBPP ea (Set.univ : Set α) :=
  (InP.univ ea).inBPP

/-- Closure of `InBPP` under set complement ($\mathrm{BPP} = \mathrm{coBPP}$). -/
theorem InBPP.compl {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InBPP ea L) :
    InBPP ea Lᶜ := by
  rcases inBPP_iff.mp hL with ⟨r, V, hVP, hVL⟩
  refine inBPP_iff.mpr ⟨r, fun p ↦ !(V p), hVP.not, fun x ↦ ?_⟩
  dsimp only
  have hpart : (acceptCoinFinset (fun p ↦ !(V p)) x (r.eval (ea x).length)).card +
      (acceptCoinFinset V x (r.eval (ea x).length)).card =
      2 ^ (r.eval (ea x).length) := by
    have hdisj : Disjoint (acceptCoinFinset (fun p ↦ !(V p)) x (r.eval (ea x).length))
        (acceptCoinFinset V x (r.eval (ea x).length)) := by
      rw [Finset.disjoint_left]
      intro coins h1 h2
      rw [mem_acceptCoinFinset] at h1 h2
      simp [h2] at h1
    have hunion : acceptCoinFinset (fun p ↦ !(V p)) x (r.eval (ea x).length) ∪
        acceptCoinFinset V x (r.eval (ea x).length) = Finset.univ := by
      ext coins
      simp only [Finset.mem_union, mem_acceptCoinFinset, Finset.mem_univ, iff_true]
      cases V (x, List.ofFn coins) <;> simp
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
    exact hcard.symm
  obtain ⟨hyes, hno⟩ := hVL x
  refine ⟨fun hxc ↦ ?_, fun hxc ↦ ?_⟩
  · have h := hno hxc
    omega
  · have h := hyes (Set.notMem_compl_iff.mp hxc)
    omega

/-- Prefix truncation `(L, k) ↦ L.take k` on `List Bool × ℕ` is computable in polynomial time. -/
theorem computableInPolyTime_list_take :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.take p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hlen : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  have hk : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.2) :=
    computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
  have hmin : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ min p.2 p.1.length) :=
    (ComputableInPolyTime.ite ((hk.prodMk hlen).comp computableInPolyTime_le_unary) hk hlen).of_eq
      fun ⟨L, k⟩ ↦ by
        dsimp only [Function.comp_apply]
        by_cases h : k ≤ L.length <;> simp [h, Nat.min_def]
  have hget : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1.getD q.2 false) :=
    (((computableInPolyTime_fst enc unaryUnit).comp
      (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)).prodMk
        (computableInPolyTime_snd enc unaryUnit)).comp computableInPolyTime_list_getD
  refine (hmin.build_bool_list hget).of_eq fun ⟨L, k⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  have hiL : i < L.length := lt_of_lt_of_le h1 (min_le_right k L.length)
  simp [List.getD_eq_getElem?_getD, hiL]

private lemma card_filter_prefix_ofFn {m M : ℕ} (hmM : m ≤ M) (P : List Bool → Bool) :
    (Finset.univ.filter (fun coins : Fin M → Bool ↦ P ((List.ofFn coins).take m) = true)).card =
      2 ^ (M - m) *
        (Finset.univ.filter (fun pre : Fin m → Bool ↦ P (List.ofFn pre) = true)).card := by
  let splitEquiv : (Fin M → Bool) ≃ (Fin m → Bool) × (Fin (M - m) → Bool) :=
    { toFun := fun c ↦ (fun i ↦ c ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩,
        fun j ↦ c ⟨m + j.val, by omega⟩)
      invFun := fun pq k ↦
        if h : k.val < m then pq.1 ⟨k.val, h⟩ else pq.2 ⟨k.val - m, by omega⟩
      left_inv := fun c ↦ by
        ext k
        by_cases h : k.val < m
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨p, q⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (m + i.val < m) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  have htake : ∀ coins : Fin M → Bool,
      (List.ofFn coins).take m = List.ofFn (splitEquiv coins).1 := fun coins ↦ by
    refine List.ext_getElem (by simp [hmM]) fun i h1 h2 ↦ ?_
    simp [splitEquiv]
  let S := Finset.univ.filter (fun pre : Fin m → Bool ↦ P (List.ofFn pre) = true)
  let T : Finset (Fin (M - m) → Bool) := Finset.univ
  have hbij : (Finset.univ.filter
      (fun coins : Fin M → Bool ↦ P ((List.ofFn coins).take m) = true)).card =
      (S ×ˢ T).card := by
    refine Finset.card_bij (fun coins _ ↦ splitEquiv coins) ?_ ?_ ?_
    · intro coins hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake] at hc
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
        Finset.mem_univ _⟩
    · intro c₁ _ c₂ _ heq
      exact splitEquiv.injective heq
    · intro pq hpq
      rcases Finset.mem_product.mp hpq with ⟨hp, _⟩
      refine ⟨splitEquiv.symm pq, ?_, splitEquiv.apply_symm_apply pq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake,
        splitEquiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hp).2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- Downward closure of `InBPP` under polynomial-time many-one (Karp) reductions: if
`PolyTimeManyOneReducible ea eb L₁ L₂` and `L₂ ∈ InBPP eb`, then `L₁ ∈ InBPP ea`. -/
theorem InBPP.of_manyOneReducible {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InBPP eb L₂) : InBPP ea L₁ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hfP, hfL⟩
  rcases computableInPolyTime_iff.mp hfP with ⟨Mf⟩
  rcases inBPP_iff.mp h₂ with ⟨r₂, V₂, hVP, hVL⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let _ := Mf.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mf.inputAlphabet
  let _ := MV.tm.Γk₀Fin
  let _ : Fintype (βΓ ⊕ Bool) := Fintype.ofEquiv _ MV.inputAlphabet
  let _ : Fintype βΓ := Fintype.ofInjective (Sum.inl : βΓ → βΓ ⊕ Bool) Sum.inl_injective
  let B : Polynomial ℕ := Mf.outputBoundPoly
  let r₁ : Polynomial ℕ := r₂.comp B
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hfx : ComputableInPolyTime enc eb (fun p : α × List Bool ↦ f p.1) :=
    (computableInPolyTime_fst ea (id : List Bool → List Bool)).comp hfP
  have hm : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ r₂.eval (eb (f p.1)).length) :=
    hfx.comp (computableInPolyTime_evalPoly_unary eb r₂)
  have hcoins : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2) :=
    computableInPolyTime_snd ea (id : List Bool → List Bool)
  have htrunc : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (r₂.eval (eb (f p.1)).length)) :=
    (hcoins.prodMk hm).comp computableInPolyTime_list_take
  let V₁ : α × List Bool → Bool := fun p ↦ V₂ (f p.1, p.2.take (r₂.eval (eb (f p.1)).length))
  have hV₁P : ComputableInPolyTime enc encodeBool V₁ := (hfx.prodMk htrunc).comp hVP
  refine inBPP_iff.mpr ⟨r₁, V₁, hV₁P, fun x ↦ ?_⟩
  dsimp only
  set m := r₂.eval (eb (f x)).length
  set M := r₁.eval (ea x).length
  have hmM : m ≤ M := by
    dsimp only [m, M, r₁]
    rw [Polynomial.eval_comp]
    exact r₂.monotone_eval_nat (Mf.length_output_le x)
  have hcard : (acceptCoinFinset V₁ x M).card =
      2 ^ (M - m) * (acceptCoinFinset V₂ (f x) m).card := by
    dsimp only [acceptCoinFinset, V₁]
    exact card_filter_prefix_ofFn hmM (fun w ↦ V₂ (f x, w))
  have hpow : 2 ^ M = 2 ^ (M - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmM]
  obtain ⟨hyes, hno⟩ := hVL (f x)
  rw [hfL x, hcard, hpow]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · calc
      2 * (2 ^ (M - m) * 2 ^ m) = 2 ^ (M - m) * (2 * 2 ^ m) := by ring
      _ ≤ 2 ^ (M - m) * (3 * (acceptCoinFinset V₂ (f x) m).card) :=
          Nat.mul_le_mul_left _ (hyes hx)
      _ = 3 * (2 ^ (M - m) * (acceptCoinFinset V₂ (f x) m).card) := by ring
  · calc
      3 * (2 ^ (M - m) * (acceptCoinFinset V₂ (f x) m).card) =
          2 ^ (M - m) * (3 * (acceptCoinFinset V₂ (f x) m).card) := by ring
      _ ≤ 2 ^ (M - m) * 2 ^ m := Nat.mul_le_mul_left _ (hno hx)

/-! ### Section 3: Canonical `NPSubsetBPP` Conjecture and Cook–Levin 3-SAT Equivalence -/

/-- Canonical complexity-theoretic conjecture $\mathrm{NP} \subseteq \mathrm{BPP}$: every
nondeterministic polynomial-time decision language `L : Set α` over a finite alphabet `αΓ` belongs
to bounded-error probabilistic polynomial time `InBPP ea L`. -/
def NPSubsetBPP : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InBPP ea L

/-- Definitional unfolding of `Computability.NPSubsetBPP`. -/
lemma npSubsetBPP_def :
    NPSubsetBPP =
      (∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InBPP ea L) := rfl

/-- Equivalence characterization of `Computability.NPSubsetBPP`. -/
lemma npSubsetBPP_iff :
    NPSubsetBPP ↔
      ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InBPP ea L :=
  Iff.rfl

/-- **Cook–Levin Collapse Equivalence for $\mathrm{NP} \subseteq \mathrm{BPP}$**:
`NPSubsetBPP` holds globally across all finite-alphabet encodings if and only if canonical 3-SAT
(`threeSATLanguage` under `encodeThreeSAT`) belongs to `InBPP encodeThreeSAT`. -/
theorem npSubsetBPP_iff_threeSATLanguage_inBPP :
    NPSubsetBPP ↔ InBPP encodeThreeSAT threeSATLanguage :=
  ⟨fun h ↦ h encodeThreeSAT threeSATLanguage threeSATLanguage_inNP,
   fun h3SAT _ _ _ _ _ hNP ↦
     InBPP.of_manyOneReducible (polyTimeManyOneReducible_of_inNP_threeSAT hNP) h3SAT⟩

/-- If a language `L` over `(β, eb)` reduces from `threeSATLanguage` and belongs to `InBPP eb`,
then `NPSubsetBPP` holds. -/
theorem npSubsetBPP_of_threeSAT_reducible_inBPP {β βΓ : Type} {eb : β → List βΓ} {L : Set β}
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L) (hBPP : InBPP eb L) :
    NPSubsetBPP :=
  npSubsetBPP_iff_threeSATLanguage_inBPP.mpr (InBPP.of_manyOneReducible hred hBPP)

/-- Same-encoding $\mathrm{NP}$-hardness collapse to $\mathrm{BPP}$: if `L : Set α` is
`IsNPHard ea` and belongs to `InBPP ea`, then every `L' : Set α` in `InNP ea` belongs to
`InBPP ea`. -/
theorem IsNPHard.inBPP_of_inNP {α αΓ : Type} {ea : α → List αΓ} {L L' : Set α}
    (hHard : IsNPHard ea L) (hBPP : InBPP ea L) (hNP : InNP ea L') : InBPP ea L' :=
  InBPP.of_manyOneReducible (isNPHard_iff.mp hHard L' hNP) hBPP

/-- For any `IsNPComplete encodeThreeSAT` language `L` on `ThreeSATInstance`, `L ∈ InBPP
encodeThreeSAT` if and only if `NPSubsetBPP`. -/
theorem IsNPComplete.inBPP_iff_npSubsetBPP_threeSAT {L : Set ThreeSATInstance}
    (hL : IsNPComplete encodeThreeSAT L) :
    InBPP encodeThreeSAT L ↔ NPSubsetBPP := by
  rcases isNPComplete_iff.mp hL with ⟨hNP, hHard⟩
  exact ⟨fun hBPP ↦ npSubsetBPP_iff_threeSATLanguage_inBPP.mpr
    (hHard.inBPP_of_inNP hBPP threeSATLanguage_inNP),
   fun hSub ↦ hSub encodeThreeSAT L hNP⟩

/-! ### Section 4: Recursion-Theoretic Computability and Unconditional Separation Witnesses -/

private lemma nodup_wordsOfLen (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    rw [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (List.cons_injective (a := false)),
      ih.map (List.cons_injective (a := true)), fun a ha b hb hab ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    cases hab

private lemma length_wordsOfLen (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih => simp [wordsOfLen, ih, Nat.pow_succ]; ring

private lemma countP_wordsOfLen_eq_card_acceptCoinFinset {α : Type}
    (V : α × List Bool → Bool) (x : α) (m : ℕ) :
    (wordsOfLen m).countP (fun w ↦ V (x, w)) = (acceptCoinFinset V x m).card := by
  have hflt : ((wordsOfLen m).filter (fun w ↦ V (x, w))).length =
      (acceptCoinFinset V x m).card := by
    have hnodup : ((wordsOfLen m).filter (fun w ↦ V (x, w))).Nodup :=
      (nodup_wordsOfLen m).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij
      (fun w hw ↦ fun i : Fin m ↦
        have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
        w[i.val]'((mem_wordsOfLen.mp hmem) ▸ i.isLt))
      ?_ ?_ ?_
    · intro w hw
      rcases List.mem_filter.mp (List.mem_toFinset.mp hw) with ⟨hm, hV⟩
      have hlen : w.length = m := mem_wordsOfLen.mp hm
      have hofFn : (List.ofFn fun i : Fin m ↦ w[i.val]'(hlen ▸ i.isLt)) = w :=
        List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
      rw [mem_acceptCoinFinset, hofFn]
      exact hV
    · intro w₁ hw₁ w₂ hw₂ heq
      have hlen₁ : w₁.length = m :=
        mem_wordsOfLen.mp (List.mem_filter.mp (List.mem_toFinset.mp hw₁)).1
      have hlen₂ : w₂.length = m :=
        mem_wordsOfLen.mp (List.mem_filter.mp (List.mem_toFinset.mp hw₂)).1
      refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ _ ↦ ?_
      exact congrFun heq ⟨i, hlen₁ ▸ hi₁⟩
    · intro coins hc
      rw [mem_acceptCoinFinset] at hc
      refine ⟨List.ofFn coins, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨mem_wordsOfLen.mpr (by simp), hc⟩), ?_⟩
      ext i; simp
  rwa [List.countP_eq_length_filter]

private lemma computable_countP_words {β : Type*} [Primcodable β]
    {f : ℕ → List β} {p : ℕ → β → Bool}
    (hf : _root_.Computable f) (hp : Computable₂ p) :
    _root_.Computable (fun n ↦ (f n).countP (p n)) := by
  have hsnd₂ : _root_.Computable (fun s : ℕ × (ℕ × (ℕ × List β)) ↦ s.2.2) :=
    Computable.snd.comp Computable.snd
  have hhd_true : _root_.Computable (fun s : ℕ × (ℕ × (ℕ × List β)) ↦
      (s.2.2.2.head?.map (p s.1)).getD false) :=
    Primrec.option_getD.to_comp.comp
      (Computable.option_map (Primrec.list_head?.to_comp.comp (Computable.snd.comp hsnd₂))
        (hp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
      (Computable.const false)
  have hcnt_next : _root_.Computable (fun s : ℕ × (ℕ × (ℕ × List β)) ↦
      bif (s.2.2.2.head?.map (p s.1)).getD false then s.2.2.1.succ else s.2.2.1) :=
    Computable.cond hhd_true
      (Primrec.succ.to_comp.comp (Computable.fst.comp hsnd₂))
      (Computable.fst.comp hsnd₂)
  have hstep : Computable₂ (fun (n : ℕ) (s : ℕ × (ℕ × List β)) ↦
      (bif (s.2.2.head?.map (p n)).getD false then s.2.1.succ else s.2.1, s.2.2.tail)) :=
    Computable.pair hcnt_next (Primrec.list_tail.to_comp.comp (Computable.snd.comp hsnd₂))
  have hrec := Computable.fst.comp
    (Computable.nat_rec (Primrec.list_length.to_comp.comp hf)
      (Computable.pair (Computable.const 0) hf) hstep)
  refine hrec.of_eq fun n ↦ ?_
  have haux : ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ ℕ × List β) (0, f n)
        (fun _ ih ↦
          (bif (ih.2.head?.map (p n)).getD false then ih.1.succ else ih.1, ih.2.tail)) k =
        (((f n).take k).countP (p n), (f n).drop k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      dsimp only; rw [ih]
      rcases hd : (f n).drop k with _ | ⟨x, xs⟩
      · have hlen : (f n).length ≤ k := List.drop_eq_nil_iff.mp hd
        have hlen1 : (f n).length ≤ k + 1 := hlen.trans (Nat.le_succ k)
        rw [List.take_of_length_le hlen, List.take_of_length_le hlen1,
          List.drop_eq_nil_iff.mpr hlen1]; simp
      · have hlt : k < (f n).length := by
          by_contra hge; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at hd; cases hd
        have htake : (f n).take (k + 1) = (f n).take k ++ [x] := by
          have h1 := congrArg (List.take (k + 1)) (List.take_append_drop k (f n)).symm
          rw [hd, List.take_append, List.length_take_of_le hlt.le,
            List.take_of_length_le (List.length_take_le k (f n) |>.trans (Nat.le_succ k)),
            Nat.add_sub_cancel_left] at h1
          exact h1
        have hdrop : (f n).drop (k + 1) = xs := by
          rw [← List.drop_drop, hd]; rfl
        simp only [htake, hdrop, List.head?_cons, Option.map_some, Option.getD_some,
          List.countP_append, List.countP_singleton]
        cases p n x <;> simp
  have hfin := congrArg Prod.fst (haux (f n).length)
  dsimp only at hfin ⊢
  rwa [List.take_length] at hfin

/-- Every set `L ∈ InBPP encodingNatBool.encode` over binary natural-number encodings is a
decidable (`ComputablePred`) subset of `ℕ`. -/
theorem InBPP.computablePred_encodeNat {L : Set ℕ} (hL : InBPP encodingNatBool.encode L) :
    ComputablePred (· ∈ L) := by
  classical
  rcases inBPP_iff.mp hL with ⟨r, V, hVP, hVL⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  have henc_pair : Primrec (encodeProdList encodingNatBool.encode (id : List Bool → List Bool)) :=
    (Primrec.list_append.comp
      (Primrec.list_map (Turing.primrec_encodeNat.comp Primrec.fst)
        (Primrec.sumInl.comp Primrec.snd).to₂)
      (Primrec.list_map Primrec.snd (Primrec.sumInr.comp Primrec.snd).to₂)).of_eq
      fun ⟨n, w⟩ ↦ by simp [encodingNatBool]
  have hV_comp : _root_.Computable V :=
    MV.toTM2ComputableInTime.toTM2Computable.computable_of_encoding
      henc_pair.to_comp Primrec.list_headI.to_comp (fun _ ↦ rfl)
  have hm_comp : _root_.Computable (fun n : ℕ ↦ r.eval (encodingNatBool.encode n).length) :=
    (computable_poly_eval r).comp
      (Primrec.list_length.to_comp.comp Turing.primrec_encodeNat.to_comp)
  have hwords : _root_.Computable (fun n : ℕ ↦
      wordsOfLen (r.eval (encodingNatBool.encode n).length)) :=
    primrec_wordsOfLen.to_comp.comp hm_comp
  have hcnt : _root_.Computable (fun n : ℕ ↦
      (wordsOfLen (r.eval (encodingNatBool.encode n).length)).countP (fun w ↦ V (n, w))) :=
    computable_countP_words hwords
      (hV_comp.comp (Computable.pair Computable.fst Computable.snd)).to₂
  have htot : _root_.Computable (fun n : ℕ ↦
      (wordsOfLen (r.eval (encodingNatBool.encode n).length)).length) :=
    Primrec.list_length.to_comp.comp hwords
  rcases Primrec.nat_le with ⟨_, hle_prim⟩
  have hdec_comp : _root_.Computable (fun n : ℕ ↦
      decide (2 * (wordsOfLen (r.eval (encodingNatBool.encode n).length)).length ≤
        3 * (wordsOfLen (r.eval (encodingNatBool.encode n).length)).countP (fun w ↦ V (n, w)))) :=
    (hle_prim.to_comp.comp
      (Computable.pair (Primrec.nat_mul.to_comp.comp (Computable.const 2) htot)
        (Primrec.nat_mul.to_comp.comp (Computable.const 3) hcnt))).of_eq fun n ↦ by
      simp only [decide_eq_decide]
  refine ComputablePred.computable_iff.mpr ⟨_, hdec_comp, funext fun n ↦ propext ?_⟩
  simp only [decide_eq_true_iff]
  rw [length_wordsOfLen, countP_wordsOfLen_eq_card_acceptCoinFinset]
  obtain ⟨hyes, hno⟩ := hVL n
  refine ⟨fun hn ↦ hyes hn, fun hge ↦ ?_⟩
  by_contra hnot
  have hle := hno hnot
  have hpos : 0 < 2 ^ r.eval (encodingNatBool.encode n).length := Nat.two_pow_pos _
  omega

/-- Unconditional positive witness (unary): the set of unary perfect squares belongs to
`InBPP unaryUnit`. -/
theorem inBPP_isSquare_unary : InBPP unaryUnit {n : ℕ | ∃ k, k * k = n} :=
  inP_isSquare_unary.inBPP

/-- Unconditional positive witness (binary): `{n : ℕ | Even n}` belongs to
`InBPP encodingNatBool.encode`. -/
theorem inBPP_even_encodeNat : InBPP encodingNatBool.encode {n : ℕ | Even n} :=
  inP_even_encodeNat.inBPP

/-- Unconditional negative witness: the diagonal halting set lies outside
`InBPP encodingNatBool.encode`. -/
theorem not_inBPP_diagonalHalting_encodeNat :
    ¬ InBPP encodingNatBool.encode
      {e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom} := fun h ↦ by
  have hnot : ¬ ComputablePred
      (fun e : ℕ ↦ ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom) := by
    simpa only [Nat.Partrec.mem_diagonalHaltingSet] using
      Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
  exact hnot h.computablePred_encodeNat

/-- Non-vacuity and non-tautology witness for `InBPP encodingNatBool.encode`: both a nontrivial
member (`{n | Even n}`) and an explicit non-member (diagonal halting) exist. -/
theorem exists_inBPP_and_not_inBPP :
    (∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InBPP encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InBPP encodingNatBool.encode K :=
  ⟨⟨{n : ℕ | Even n}, ⟨0, Even.zero⟩, fun h ↦ by
      have h1 : (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) := h ▸ Set.mem_univ 1
      exact Nat.not_even_one h1,
    inBPP_even_encodeNat⟩,
   _, not_inBPP_diagonalHalting_encodeNat⟩

end Computability
